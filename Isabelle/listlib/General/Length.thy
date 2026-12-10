theory Length
  imports "../Base/ListInductive"
begin

text \<open>
  Mirror of @{path "../../../Rocq/listlib/General/Length.v"}.
  Rocq source SHA-256: 6632ff440c5b787fd9abb851726d2b2db98875252fcaf31f8dbcf827a250ec9e.
\<close>

context
  fixes d :: 'a
begin

lemma Zlength_nonneg:
  "0 \<le> Zlength xs"
  by simp

lemma Zlength_app:
  "Zlength (xs @ ys) = Zlength xs + Zlength ys"
  by simp

lemma Zlength_app_cons:
  "Zlength (xs @ [a]) = Zlength xs + 1"
  by simp

lemma app_Znth1:
  assumes "0 \<le> i" "i < Zlength xs"
  shows "Znth i (xs @ ys) d = Znth i xs d"
proof -
  have "nat i < length xs" using assms by simp
  then show ?thesis by (simp add: Znth_def nth_append)
qed

lemma app_Znth2:
  assumes "Zlength xs \<le> i"
  shows "Znth i (xs @ ys) d = Znth (i - Zlength xs) ys d"
proof -
  have nonneg: "0 \<le> i" using assms by simp
  have ix: "length xs \<le> nat i" using assms nonneg by simp
  have n: "nat i - length xs = nat (i - int (length xs))"
    using assms nonneg by simp
  show ?thesis
  proof (cases "nat i - length xs < length ys")
    case True
    then have "nat i < length xs + length ys" using ix by linarith
    with True ix n show ?thesis by (simp add: Znth_def nth_append)
  next
    case False
    then have "length xs + length ys \<le> nat i" using ix by linarith
    with False ix n show ?thesis by (simp add: Znth_def nth_append)
  qed
qed


lemma Znth_indep:
  assumes "0 \<le> n" "n < Zlength xs"
  shows "Znth n xs d = Znth n xs d'"
proof -
  have "nat n < length xs" using assms by simp
  then show ?thesis by (simp add: Znth_def)
qed

lemma replace_nth_app_l:
  assumes "n < length xs"
  shows "replace_nth n (xs @ ys) a = replace_nth n xs a @ ys"
  using assms by (simp add: replace_nth_def list_update_append)

lemma replace_nth_app_r:
  assumes "length xs \<le> n"
  shows "replace_nth n (xs @ ys) a =
    replace_nth n xs a @ replace_nth (n - length xs) ys a"
  using assms
  by (simp add: replace_nth_def list_update_append list_update_beyond)

lemma replace_Znth_app_l:
  assumes "0 \<le> n" "n < Zlength xs"
  shows "replace_Znth n a (xs @ ys) = replace_Znth n a xs @ ys"
  using assms by (simp add: replace_Znth_def replace_nth_app_l)

lemma replace_Znth_app_r:
  assumes "Zlength xs \<le> n"
  shows "replace_Znth n a (xs @ ys) =
    replace_Znth n a xs @ replace_Znth (n - Zlength xs) a ys"
proof (cases "n < 0")
  case True
  with assms show ?thesis by simp
next
  case False
  have n: "nat n - length xs = nat (n - int (length xs))"
    using assms False by simp
  show ?thesis
    using assms False
    by (simp add: replace_Znth_def replace_nth_app_r n)
qed

lemma replace_Znth_nothing:
  assumes "Zlength xs \<le> n"
  shows "replace_Znth n a xs = xs"
proof -
  have "length xs \<le> nat n" using assms by simp
  then show ?thesis
    by (simp add: replace_Znth_def replace_nth_def list_update_beyond)
qed

lemma Znth_error_range:
  assumes "Znth_error xs n = Some a"
  shows "0 \<le> n \<and> n < Zlength xs"
  using assms by (auto simp: Znth_error_def split: if_splits)

lemma Znth_error_Some_cons:
  assumes "n = m + 1" "Znth_error xs m = Some a"
  shows "Znth_error (x # xs) n = Some a"
proof -
  have range: "0 \<le> m" "m < Zlength xs"
    using Znth_error_range[OF assms(2)] by auto
  have bound: "nat m < length xs" using range by simp
  have value_eq: "xs ! nat m = a"
    using assms(2) range bound by (simp add: Znth_error_def)
  show ?thesis
    using assms range bound value_eq by (simp add: Znth_error_def nat_add_distrib)
qed

lemma sublist_length:
  assumes "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
  shows "length (sublist lo hi xs) = nat (hi - lo)"
  using assms by (simp add: sublist_def)

lemma sublist_app_exact1:
  "sublist 0 (Zlength xs) (xs @ ys) = xs"
  by (simp add: sublist_def)

lemma sublist_split_app_l:
  assumes "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
  shows "sublist lo hi (xs @ ys) = sublist lo hi xs"
  using assms by (simp add: sublist_def take_append)

lemma sublist_single:
  assumes "0 \<le> n" "n < Zlength xs"
  shows "sublist n (n + 1) xs = [Znth n xs d]"
proof -
  have bound: "nat n < length xs" using assms by simp
  have nplus: "nat (n + 1) = Suc (nat n)" using assms by simp
  have take: "take (Suc (nat n)) xs = take (nat n) xs @ [xs ! nat n]"
    using bound by (simp add: take_Suc_conv_app_nth)
  show ?thesis
    using assms bound by (simp add: sublist_def Znth_def take nplus)
qed


lemma sublist_split:
  assumes "0 \<le> lo" "lo \<le> mid" "mid \<le> hi" "hi \<le> Zlength xs"
  shows "sublist lo hi xs = sublist lo mid xs @ sublist mid hi xs"
proof -
  have hlo: "nat lo \<le> nat mid" and hmid: "nat mid \<le> nat hi"
    using assms by simp_all
  have hhi: "nat hi \<le> length xs" using assms by simp
  have sum: "nat hi - nat lo = (nat mid - nat lo) + (nat hi - nat mid)"
    using hlo hmid by linarith
  have drops: "drop (nat mid) xs = drop (nat mid - nat lo) (drop (nat lo) xs)"
    using hlo by (simp add: drop_drop)
  show ?thesis
    unfolding sublist_def drop_take
    using sum drops by (simp add: take_add)
qed

lemma Zlength_sublist:
  assumes "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
  shows "Zlength (sublist lo hi xs) = hi - lo"
  using sublist_length[OF assms] assms by simp

lemma Zlength_sublist0:
  assumes "0 \<le> hi" "hi \<le> Zlength xs"
  shows "Zlength (sublist 0 hi xs) = hi"
  using Zlength_sublist[of 0 hi xs] assms by simp

lemma sublist_self:
  assumes "x = Zlength xs"
  shows "sublist 0 x xs = xs"
  using assms by (simp add: sublist_def)

lemma Zlength_sublist':
  "Zlength (sublist i j xs) = int (min (nat j) (length xs) - nat i)"
  by (simp add: sublist_def)

lemma sublist_split_app_r:
  assumes "Zlength xs = len" "len \<le> lo" "lo \<le> hi"
  shows "sublist lo hi (xs @ ys) = sublist (lo - len) (hi - len) ys"
proof (cases "lo < 0")
  case True
  with assms show ?thesis by simp
next
  case False
  have hlen: "0 \<le> len" using assms by simp
  have nlo: "nat lo - length xs = nat (lo - len)"
    using assms False by simp
  have nhi: "nat hi - length xs = nat (hi - len)"
    using assms False hlen by simp
  show ?thesis
    using assms False hlen
    by (simp add: sublist_def take_append drop_append nlo nhi)
qed

lemma sublist_cons1:
  assumes "1 \<le> n"
  shows "sublist 0 n (a # xs) = a # sublist 0 (n - 1) xs"
proof -
  have "nat n = Suc (nat (n - 1))" using assms by simp
  then show ?thesis by (simp add: sublist_def)
qed

lemma sublist_cons2:
  assumes "1 \<le> m" "m \<le> n" "n \<le> Zlength (a # xs)"
  shows "sublist m n (a # xs) = sublist (m - 1) (n - 1) xs"
proof -
  have m: "nat m = Suc (nat (m - 1))" using assms by simp
  have n: "nat n = Suc (nat (n - 1))" using assms by simp
  show ?thesis using assms m n by (simp add: sublist_def)
qed

lemma Znth_sublist:
  assumes "0 \<le> lo" "0 \<le> i" "i < hi - lo"
  shows "Znth i (sublist lo hi xs) d = Znth (i + lo) xs d"
proof -
  have hnat: "nat i < nat hi - nat lo" using assms by simp
  note base_rule = Positional.nth_sublist[OF hnat, of xs d]
  have index: "nat (i + lo) = nat i + nat lo" using assms by simp
  show ?thesis
    using base_rule
    by (simp only: Znth_def sublist_def Nsublist_def index)
qed

lemma Znth_sublist0:
  assumes "0 \<le> i" "i < hi"
  shows "Znth i (sublist 0 hi xs) d = Znth i xs d"
  using assms by (simp add: Znth_sublist)

lemma Znth_sublist_lt:
  assumes "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
    "0 \<le> i" "i < hi - lo"
  shows "Znth i (sublist lo hi xs) d = Znth (lo + i) xs d"
  using assms by (simp add: Znth_sublist add.commute)

lemma Znth_sublist_ge:
  assumes "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs" "hi - lo \<le> i"
  shows "Znth i (sublist lo hi xs) d = d"
proof (cases "i < 0")
  case True
  with assms show ?thesis by simp
next
  case False
  have len: "length (sublist lo hi xs) = nat (hi - lo)"
    using sublist_length[OF assms(1-3)] .
  have "length (sublist lo hi xs) \<le> nat i"
    using assms False len by simp
  then show ?thesis by (simp add: Znth_def)
qed


lemma list_eq_ext:
  "xs = ys \<longleftrightarrow>
    (Zlength xs = Zlength ys \<and>
     (\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> Znth i xs d = Znth i ys d))"
proof
  assume "xs = ys"
  then show "Zlength xs = Zlength ys \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> Znth i xs d = Znth i ys d)"
    by simp
next
  assume h: "Zlength xs = Zlength ys \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> Znth i xs d = Znth i ys d)"
  have len: "length xs = length ys" using h by simp
  show "xs = ys"
  proof (rule nth_equalityI[OF len])
    fix n
    assume n: "n < length xs"
    have "Znth (int n) xs d = Znth (int n) ys d"
      using h n by simp
    with n len show "xs ! n = ys ! n" by (simp add: Znth_def)
  qed
qed

lemma length_nonnil:
  assumes "xs \<noteq> []"
  shows "0 < length xs"
  using assms by (cases xs; simp_all)

lemma nth_sublist:
  assumes "i < hi - lo"
  shows "rocq_nth i (Nsublist lo hi xs) d = rocq_nth (i + lo) xs d"
  using assms by (rule Positional.nth_sublist)


lemma length_sublist:
  assumes "lo \<le> hi" "hi \<le> length xs"
  shows "length (Nsublist lo hi xs) = hi - lo"
  using assms by (simp add: Nsublist_def)

lemma length_sublist':
  "length (Nsublist i j xs) = min j (length xs) - i"
  by (simp add: Nsublist_def)

lemma sublist_nil:
  assumes "b \<le> a"
  shows "Nsublist a b xs = []"
  using assms by (simp add: Nsublist_def drop_all)

lemma Nsublist_single:
  assumes "n < length xs"
  shows "Nsublist n (n + 1) xs = [rocq_nth n xs d]"
proof -
  have "take (Suc n) xs = take n xs @ [xs ! n]"
    using assms by (simp add: take_Suc_conv_app_nth)
  then show ?thesis using assms by (simp add: Nsublist_def)
qed

lemma sublist_one_ele:
  assumes "i < length xs" "ch = rocq_nth i xs d"
  shows "Nsublist 0 i xs @ [ch] = Nsublist 0 (i + 1) xs"
  using assms Nsublist_single[of i xs]
  by (simp add: Nsublist_def take_Suc_conv_app_nth)

lemma sublist_one_ele':
  assumes "i < length xs"
  shows "Nsublist 0 (i + 1) xs = Nsublist 0 i xs @ [rocq_nth i xs d]"
  using sublist_one_ele[OF assms, of "rocq_nth i xs d"] by simp

lemma sublist_single':
  assumes "0 < n" "n \<le> length xs"
  shows "Nsublist (n - 1) n xs = [rocq_nth (n - 1) xs d]"
proof -
  have bound: "n - 1 < length xs" using assms by linarith
  have h: "Nsublist (n - 1) ((n - 1) + 1) xs = [rocq_nth (n - 1) xs d]"
    by (rule Nsublist_single[OF bound])
  show ?thesis using h assms by simp
qed


lemma Nsublist_self:
  assumes "x = length xs"
  shows "Nsublist 0 x xs = xs"
  using assms by (simp add: Nsublist_def)

lemma Nsublist_split_app_l:
  assumes "lo \<le> hi" "hi \<le> length xs"
  shows "Nsublist lo hi (xs @ ys) = Nsublist lo hi xs"
  using assms by (simp add: Nsublist_def take_append)

lemma Nsublist_split_app_r:
  assumes "length xs = len" "len \<le> lo" "lo \<le> hi"
  shows "Nsublist lo hi (xs @ ys) = Nsublist (lo - len) (hi - len) ys"
  using assms by (simp add: Nsublist_def take_append drop_append)

lemma Nsublist_split:
  assumes "lo \<le> mid" "mid \<le> hi" "hi \<le> length xs"
  shows "Nsublist lo hi xs = Nsublist lo mid xs @ Nsublist mid hi xs"
proof -
  have sum: "hi - lo = (mid - lo) + (hi - mid)" using assms by linarith
  have drops: "drop mid xs = drop (mid - lo) (drop lo xs)"
    using assms by (simp add: drop_drop)
  show ?thesis
    unfolding Nsublist_def drop_take
    using sum drops by (simp add: take_add)
qed

end

end
