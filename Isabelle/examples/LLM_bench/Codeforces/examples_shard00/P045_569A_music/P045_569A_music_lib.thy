theory P045_569A_music_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition DownloadedAt :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "DownloadedAt s q time = s + (time * (q - 1)) div q"

definition CanFinishFrom :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "CanFinishFrom t s q start \<longleftrightarrow> DownloadedAt s q (start + t) \<ge> t"

definition PlaybackStarts :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "PlaybackStarts t s q starts \<longleftrightarrow>
    0 < Positional.Zlength starts \<and> Positional.Znth 0 starts 0 = 0 \<and>
    (\<forall>i. 0 \<le> i \<and> i < Positional.Zlength starts - 1 \<longrightarrow>
      Positional.Znth (i+1) starts 0 - Positional.Znth i starts 0 =
        DownloadedAt s q (Positional.Znth (i+1) starts 0) \<and>
      \<not> CanFinishFrom t s q (Positional.Znth i starts 0)) \<and>
    CanFinishFrom t s q (Positional.Znth (Positional.Zlength starts - 1) starts 0)"

definition Pre :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Pre t s q \<longleftrightarrow> 2 \<le> q \<and> q \<le> 10000 \<and> 1 \<le> s \<and> s < t \<and> t \<le> 100000"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec t s q out \<longleftrightarrow> (\<exists>starts. PlaybackStarts t s q starts \<and> out = Positional.Zlength starts)"

definition MusicLoopInvariant :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MusicLoopInvariant t initial q cnt current \<longleftrightarrow>
    0 \<le> cnt \<and> current = initial * zpow q cnt \<and>
    (\<forall>i. 0 \<le> i \<and> i < cnt \<longrightarrow> initial * zpow q i < t)"

lemma Zlength_map__final_result:
  "Positional.Zlength (map f xs) = Positional.Zlength xs"
  by simp

lemma Znth_map__final_result:
  assumes "0 \<le> i \<and> i < Positional.Zlength xs"
  shows "Positional.Znth i (map f xs) db = f (Positional.Znth i xs da)"
proof -
  have b: "nat i < length xs" using assms by (auto simp: nat_less_iff)
  show ?thesis by (simp add: Positional.Znth_def b)
qed

lemma Zlength_Zrange_aux__final_result:
  "Positional.Zlength (Zrange_aux low m) = int m"
  by (induction m arbitrary: low) simp_all

lemma Zlength_Zrange__final_result:
  "low \<le> high \<Longrightarrow> Positional.Zlength (Zrange low high) = high - low"
  by (simp only: Zrange_def Zlength_Zrange_aux__final_result; simp)

lemma Znth_Zrange_aux__final_result:
  assumes "0 \<le> i \<and> i < int m"
  shows "Positional.Znth i (Zrange_aux low m) 0 = low + i"
  using assms
proof (induction m arbitrary: low i)
  case 0 then show ?case by simp
next
  case (Suc m)
  show ?case
  proof (cases "i = 0")
    case True then show ?thesis by (simp add: Positional.Znth_def)
  next
    case False
    have ip: "0 < i" using Suc.prems False by linarith
    have range: "0 \<le> i - 1 \<and> i - 1 < int m" using Suc.prems ip by (simp; linarith)
    show ?thesis using Suc.IH[OF range, of "low+1"]
      by (simp add: Positional.Znth_cons[OF ip] algebra_simps)
  qed
qed

lemma Znth_Zrange__final_result:
  assumes "low \<le> high" "0 \<le> i \<and> i < high - low"
  shows "Positional.Znth i (Zrange low high) 0 = low + i"
  unfolding Zrange_def using assms
  by (intro Znth_Zrange_aux__final_result) simp

lemma geometric_quotient_exact__final_result:
  assumes "1 < q" "0 \<le> i"
  shows "(q-1) * ((zpow q i - 1) div (q-1)) = zpow q i - 1"
proof -
  have ex: "\<exists>k::int. q ^ n - 1 = (q-1)*k" for n
  proof (induction n)
    case 0 show ?case by (intro exI[of _ 0]) simp
  next
    case (Suc n)
    then obtain k where k: "q ^ n - 1 = (q-1)*k" by blast
    have "q ^ Suc n - 1 = (q-1)*(q*k+1)"
      using arg_cong[OF k, of "\<lambda>x. q*x"] by (simp add: power_Suc algebra_simps; linarith)
    then show ?case by blast
  qed
  obtain k where k: "zpow q i - 1 = (q-1)*k"
    using ex[of "nat i"] assms by (auto simp: zpow_def)
  show ?thesis using assms by (simp add: k)
qed

lemma geometric_quotient_step__final_result:
  assumes "1 < q" "0 \<le> i"
  shows "(zpow q (i+1)-1) div (q-1) = q*((zpow q i-1) div (q-1))+1"
proof -
  have ip: "0 \<le> i+1" using assms by linarith
  have power: "zpow q (i+1) = q * zpow q i"
    using assms by (simp add: zpow_def nat_add_distrib power_Suc)
  note a = geometric_quotient_exact__final_result[OF assms]
  note b = geometric_quotient_exact__final_result[OF assms(1) ip]
  have identity: "zpow q (i+1)-1 = (q-1)*(q*((zpow q i-1) div (q-1))+1)"
  proof -
    have "zpow q (i+1)-1 = q*(zpow q i-1)+(q-1)"
      using power by (simp add: algebra_simps; linarith)
    also have "... = q*((q-1)*((zpow q i-1) div (q-1)))+(q-1)"
      by (simp only: a)
    also have "... = (q-1)*(q*((zpow q i-1) div (q-1))+1)"
      by (simp add: algebra_simps mult_ac)
    finally show ?thesis .
  qed
  have "(q-1)*((zpow q (i+1)-1) div (q-1)) =
      (q-1)*(q*((zpow q i-1) div (q-1))+1)"
    using b identity by linarith
  then show ?thesis using assms by (simp; linarith)
qed

lemma music_downloaded_at_start_plus__final_result:
  assumes "1 < q" "0 \<le> i"
  shows "DownloadedAt initial q (initial*q*((zpow q i-1) div (q-1))+t) =
    initial*zpow q i + (t*(q-1)) div q"
proof -
  have algebra: "(initial*q*((zpow q i-1) div (q-1))+t)*(q-1) =
      t*(q-1) + (initial*((zpow q i-1) div (q-1))*(q-1))*q"
    by (simp add: algebra_simps mult_ac)
  note exact = geometric_quotient_exact__final_result[OF assms]
  have division: "((initial*q*((zpow q i-1) div (q-1))+t)*(q-1)) div q =
      initial*((zpow q i-1) div (q-1))*(q-1) + (t*(q-1)) div q"
    unfolding algebra using assms by simp
  have product: "initial*((zpow q i-1) div (q-1))*(q-1) = initial*(zpow q i-1)"
  proof -
    have "initial*((zpow q i-1) div (q-1))*(q-1) = initial*((q-1)*((zpow q i-1) div (q-1)))"
      by (simp add: mult_ac)
    also have "... = initial*(zpow q i-1)" by (simp only: exact)
    finally show ?thesis .
  qed
  show ?thesis unfolding DownloadedAt_def division product by (simp add: algebra_simps)
qed

lemma music_can_finish_at_start_iff__final_result:
  assumes "1 < q" "0 \<le> i"
  shows "CanFinishFrom t initial q (initial*q*((zpow q i-1) div (q-1))) \<longleftrightarrow>
    initial*zpow q (i+1) \<ge> t"
proof -
  have qp: "0 < q" using assms by linarith
  have power: "zpow q (i+1) = q*zpow q i"
    using assms by (simp add: zpow_def nat_add_distrib power_Suc)
  have quotient: "t - initial*zpow q i \<le> (t*(q-1)) div q \<longleftrightarrow>
      (t-initial*zpow q i)*q \<le> t*(q-1)"
  proof
    assume h: "t - initial*zpow q i \<le> (t*(q-1)) div q"
    have scaled: "(t-initial*zpow q i)*q \<le> ((t*(q-1)) div q)*q"
      by (rule mult_right_mono[OF h]) (use qp in linarith)
    have rem: "0 \<le> (t*(q-1)) mod q" using qp by simp
    have eq: "((t*(q-1)) div q)*q + (t*(q-1)) mod q = t*(q-1)" by simp
    show "(t-initial*zpow q i)*q \<le> t*(q-1)" using scaled rem eq by linarith
  next
    assume h: "(t-initial*zpow q i)*q \<le> t*(q-1)"
    have "((t-initial*zpow q i)*q) div q \<le> (t*(q-1)) div q"
      by (rule zdiv_mono1[OF h qp])
    then show "t-initial*zpow q i \<le> (t*(q-1)) div q" using qp by simp
  qed
  show ?thesis
    unfolding CanFinishFrom_def music_downloaded_at_start_plus__final_result[OF assms]
    using quotient power by (simp add: algebra_simps mult_ac; linarith)
qed

lemma music_restart_gap__final_result:
  assumes "1 < q" "0 \<le> i"
  shows "initial*q*((zpow q (i+1)-1) div (q-1)) - initial*q*((zpow q i-1) div (q-1)) =
    DownloadedAt initial q (initial*q*((zpow q (i+1)-1) div (q-1)))"
proof -
  have ip: "0 \<le> i+1" using assms by linarith
  have dl: "DownloadedAt initial q (initial*q*((zpow q (i+1)-1) div (q-1))) = initial*zpow q (i+1)"
    using music_downloaded_at_start_plus__final_result[OF assms(1) ip, where initial=initial and t=0] by simp
  note step = geometric_quotient_step__final_result[OF assms]
  note exact = geometric_quotient_exact__final_result[OF assms]
  have power: "zpow q (i+1) = q*zpow q i"
    using assms by (simp add: zpow_def nat_add_distrib power_Suc)
  have "initial*q*((zpow q (i+1)-1) div (q-1)) - initial*q*((zpow q i-1) div (q-1)) =
      initial*q*((q-1)*((zpow q i-1) div (q-1))+1)"
    by (simp only: step; simp add: algebra_simps mult_ac)
  also have "... = initial*q*zpow q i" by (simp only: exact; simp)
  also have "... = initial*zpow q (i+1)" by (simp add: power mult_ac)
  finally show ?thesis using dl by linarith
qed

lemma music_loop_invariant_implies_spec__final_result:
  assumes "2 \<le> q" "1 \<le> initial \<and> initial < t" "current \<ge> t"
    "MusicLoopInvariant t initial q cnt current"
  shows "Spec t initial q cnt"
proof -
  have inv: "0 \<le> cnt" "current = initial*zpow q cnt"
    "\<And>i. 0 \<le> i \<and> i < cnt \<Longrightarrow> initial*zpow q i < t"
    using assms(4) unfolding MusicLoopInvariant_def by blast+
  have nonzero: "cnt \<noteq> 0"
  proof
    assume h: "cnt=0"
    have "current=initial" using inv(2) h by (simp add: zpow_def)
    then show False using assms(2,3) by linarith
  qed
  have cp: "0 < cnt" using inv(1) nonzero by linarith
  have q: "1 < q" using assms by linarith
  let ?f = "\<lambda>i. initial*q*((zpow q i-1) div (q-1))"
  let ?xs = "map ?f (Zrange 0 cnt)"
  have len: "Positional.Zlength ?xs = cnt"
    using inv(1) by (simp only: Zlength_map__final_result Zrange_def Zlength_Zrange_aux__final_result; simp)
  have nth: "Positional.Znth i ?xs 0 = ?f i" if "0 \<le> i \<and> i < cnt" for i
  proof -
    have r: "0 \<le> i \<and> i < Positional.Zlength (Zrange 0 cnt)"
      using that inv(1) Zlength_Zrange__final_result[of 0 cnt] by simp
    show ?thesis using Znth_map__final_result[OF r, of ?f 0 0]
      Znth_Zrange__final_result[of 0 cnt i] that inv(1) by simp
  qed
  have first: "Positional.Znth 0 ?xs 0 = 0"
    using nth[of 0] cp by (simp add: zpow_def)
  have transitions: "Positional.Znth (i+1) ?xs 0 - Positional.Znth i ?xs 0 =
      DownloadedAt initial q (Positional.Znth (i+1) ?xs 0) \<and>
      \<not> CanFinishFrom t initial q (Positional.Znth i ?xs 0)"
    if "0 \<le> i \<and> i < cnt-1" for i
  proof -
    have a: "0 \<le> i \<and> i < cnt" and b: "0 \<le> i+1 \<and> i+1 < cnt" using that by linarith+
    note gap = music_restart_gap__final_result[OF q, of i initial]
    have cannot: "\<not> CanFinishFrom t initial q (?f i)"
      using music_can_finish_at_start_iff__final_result[OF q, of i t initial] inv(3)[OF b] that by auto
    show ?thesis using gap that cannot by (simp add: nth[OF a] nth[OF b])
  qed
  have last: "CanFinishFrom t initial q (Positional.Znth (cnt-1) ?xs 0)"
  proof -
    have r: "0 \<le> cnt-1 \<and> cnt-1 < cnt" using cp by linarith
    show ?thesis using assms(3) inv(2)
      music_can_finish_at_start_iff__final_result[OF q, of "cnt-1" t initial] r
      by (simp add: nth[OF r])
  qed
  have playback: "PlaybackStarts t initial q ?xs"
    unfolding PlaybackStarts_def using cp first transitions last by (simp only: len; blast)
  show ?thesis unfolding Spec_def
  proof (rule exI[where x="?xs"], rule conjI)
    show "PlaybackStarts t initial q ?xs" by (rule playback)
    show "cnt = Positional.Zlength ?xs" using len by simp
  qed
qed

end
