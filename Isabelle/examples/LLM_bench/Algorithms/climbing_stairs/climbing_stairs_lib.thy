theory climbing_stairs_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "SumLib.Sum"
begin

definition IsClimbingStep :: "int \<Rightarrow> bool" where
  "IsClimbingStep x \<longleftrightarrow> x = 1 \<or> x = 2"

definition ValidClimbingWay :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "ValidClimbingWay n xs \<longleftrightarrow> list_all IsClimbingStep xs \<and> ListLib.sum xs = n"

fun climbing_way_enum_pair :: "nat \<Rightarrow> int list list \<times> int list list" where
  "climbing_way_enum_pair 0 = ([[]], [[1]])"
| "climbing_way_enum_pair (Suc k) =
    (let previous = climbing_way_enum_pair k in
     (snd previous, map ((#) 1) (snd previous) @ map ((#) 2) (fst previous)))"

definition climbing_way_enum_nat :: "nat \<Rightarrow> int list list" where
  "climbing_way_enum_nat n = fst (climbing_way_enum_pair n)"

lemma climbing_way_enum_nat_S_S:
  "climbing_way_enum_nat (Suc (Suc n)) =
   map ((#) 1) (climbing_way_enum_nat (Suc n)) @ map ((#) 2) (climbing_way_enum_nat n)"
  by (simp add: climbing_way_enum_nat_def Let_def)

lemma climbing_steps_sum_nonnegative:
  "list_all IsClimbingStep xs \<Longrightarrow> 0 \<le> ListLib.sum xs"
  by (induction xs) (auto simp: IsClimbingStep_def ListLib.sum_def)

lemma climbing_steps_sum_zero_nil:
  "list_all IsClimbingStep xs \<Longrightarrow> ListLib.sum xs = 0 \<Longrightarrow> xs = []"
  by (cases xs) (auto simp: IsClimbingStep_def ListLib.sum_def
      dest: climbing_steps_sum_nonnegative)

lemma in_climbing_way_enum_nat:
  "xs \<in> set (climbing_way_enum_nat n) \<longleftrightarrow>
   list_all IsClimbingStep xs \<and> ListLib.sum xs = int n"
proof -
  have pair: "(\<forall>xs. xs \<in> set (climbing_way_enum_nat n) \<longleftrightarrow>
      list_all IsClimbingStep xs \<and> ListLib.sum xs = int n) \<and>
    (\<forall>xs. xs \<in> set (climbing_way_enum_nat (Suc n)) \<longleftrightarrow>
      list_all IsClimbingStep xs \<and> ListLib.sum xs = int (Suc n))" for n
  proof (induction n)
    case 0
    have one: "list_all IsClimbingStep xs \<Longrightarrow> ListLib.sum xs = 1 \<Longrightarrow> xs = [1]" for xs
    proof -
      assume H: "list_all IsClimbingStep xs" "ListLib.sum xs = 1"
      show "xs = [1]"
      proof (cases xs)
      case Nil then show ?thesis using H by (simp add: ListLib.sum_def)
      next
      case (Cons x ys)
      have T: "list_all IsClimbingStep ys" using H Cons by simp
      have N: "0 \<le> ListLib.sum ys" by (rule climbing_steps_sum_nonnegative[OF T])
      have "x = 1 \<and> ListLib.sum ys = 0"
        using H Cons N by (auto simp: IsClimbingStep_def ListLib.sum_def)
      then show ?thesis using climbing_steps_sum_zero_nil[OF T] Cons by simp
      qed
    qed
    show ?case
      by (auto simp: climbing_way_enum_nat_def ListLib.sum_def IsClimbingStep_def
          intro: climbing_steps_sum_zero_nil[unfolded IsClimbingStep_def ListLib.sum_def]
            one[unfolded IsClimbingStep_def ListLib.sum_def])
  next
    case (Suc n)
    have E0: "ys \<in> set (climbing_way_enum_nat n) \<longleftrightarrow>
        list_all IsClimbingStep ys \<and> ListLib.sum ys = int n" for ys
      using Suc.IH by blast
    have E1: "ys \<in> set (climbing_way_enum_nat (Suc n)) \<longleftrightarrow>
        list_all IsClimbingStep ys \<and> ListLib.sum ys = int (Suc n)" for ys
      using Suc.IH by blast
    have step: "xs \<in> set (climbing_way_enum_nat (Suc (Suc n))) \<longleftrightarrow>
       list_all IsClimbingStep xs \<and> ListLib.sum xs = int (Suc (Suc n))" for xs
      by (cases xs)
        (auto simp: climbing_way_enum_nat_S_S E0 E1 IsClimbingStep_def ListLib.sum_def algebra_simps)
    show ?case using Suc.IH step by blast
  qed
  show ?thesis using pair[of n] by blast
qed

lemma NoDup_climbing_way_enum_nat: "distinct (climbing_way_enum_nat n)"
proof -
  have "distinct (climbing_way_enum_nat n) \<and> distinct (climbing_way_enum_nat (Suc n))" for n
    by (induction n) (auto simp: climbing_way_enum_nat_def Let_def distinct_map inj_on_def)
  then show ?thesis by blast
qed

definition climbing_way_enum :: "int \<Rightarrow> int list list" where
  "climbing_way_enum n = (if n < 0 then [] else climbing_way_enum_nat (nat n))"

lemma climbing_way_enum_nonnegative:
  "0 \<le> n \<Longrightarrow> climbing_way_enum n = climbing_way_enum_nat (nat n)"
  by (simp add: climbing_way_enum_def)

lemma valid_climbing_way_sum_nonnegative:
  "ValidClimbingWay n xs \<Longrightarrow> 0 \<le> n"
  using climbing_steps_sum_nonnegative by (auto simp: ValidClimbingWay_def)

lemma valid_climbing_way_enum_ok:
  "ValidClimbingWay n xs \<longleftrightarrow> xs \<in> set (climbing_way_enum n)"
  by (auto simp: climbing_way_enum_def in_climbing_way_enum_nat ValidClimbingWay_def
      dest: climbing_steps_sum_nonnegative)

lemma NoDup_climbing_way_enum: "distinct (climbing_way_enum n)"
  by (simp add: climbing_way_enum_def NoDup_climbing_way_enum_nat)

interpretation finite_valid_climbing_ways: Finite "ValidClimbingWay n" "climbing_way_enum n" for n
  by unfold_locales (simp_all add: valid_climbing_way_enum_ok NoDup_climbing_way_enum)

definition ClimbingWays :: "int \<Rightarrow> int" where
  "ClimbingWays n = Finite_Operations.sum (climbing_way_enum n) (ValidClimbingWay n) (\<lambda>_. 1)"

definition ClimbingStairsCount :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "ClimbingStairsCount n result \<longleftrightarrow> result = ClimbingWays n"

lemma fold_count_is_length:
  "foldr (\<lambda>_ acc. 1 + acc) xs (0::int) = int (length xs)"
  by (induction xs) simp_all

lemma ClimbingWays_enum_length:
  "ClimbingWays n = int (length (climbing_way_enum n))"
  by (simp add: ClimbingWays_def Finite_Operations.sum_def fold_count_is_length)

lemma Z_to_nat_plus_one: "0 \<le> z \<Longrightarrow> nat (z + 1) = Suc (nat z)"
  by simp

lemma ClimbingWays_zero: "ClimbingWays 0 = 1"
  by (simp add: ClimbingWays_enum_length climbing_way_enum_def climbing_way_enum_nat_def)

lemma ClimbingWays_one: "ClimbingWays 1 = 1"
  by (simp add: ClimbingWays_enum_length climbing_way_enum_def climbing_way_enum_nat_def Let_def)

lemma ClimbingWays_next:
  "0 \<le> n \<Longrightarrow> ClimbingWays (n + 2) = ClimbingWays (n + 1) + ClimbingWays n"
proof -
  assume N: "0 \<le> n"
  have N1: "nat (n + 1) = Suc (nat n)" by (rule Z_to_nat_plus_one[OF N])
  have N2: "nat (n + 2) = Suc (Suc (nat n))"
    using Z_to_nat_plus_one[of "n + 1"] N N1 by (simp add: add.assoc)
  show ?thesis using N
    by (simp add: ClimbingWays_enum_length climbing_way_enum_nonnegative N1 N2
        climbing_way_enum_nat_S_S)
qed

lemma ClimbingStairsCount_zero: "ClimbingStairsCount 0 1"
  by (simp add: ClimbingStairsCount_def ClimbingWays_zero)

lemma ClimbingStairsCount_one: "ClimbingStairsCount 1 1"
  by (simp add: ClimbingStairsCount_def ClimbingWays_one)

lemma ClimbingStairsCount_next:
  fixes n prev curr :: int
  shows
  "0 \<le> n \<Longrightarrow> ClimbingStairsCount n prev \<Longrightarrow>
   ClimbingStairsCount (n + 1) curr \<Longrightarrow> ClimbingStairsCount (n + 2) (prev + curr)"
  by (simp add: ClimbingStairsCount_def ClimbingWays_next add.commute)

context
begin

private fun climbing_count_pair :: "nat \<Rightarrow> int \<times> int" where
  "climbing_count_pair 0 = (1, 1)"
| "climbing_count_pair (Suc n) = (snd (climbing_count_pair n),
     fst (climbing_count_pair n) + snd (climbing_count_pair n))"

private lemma climbing_count_pair_correct:
  "climbing_count_pair n = (ClimbingWays (int n), ClimbingWays (int n + 1))"
  by (induction n) (simp_all add: ClimbingWays_zero ClimbingWays_one ClimbingWays_next add.commute)

declare climbing_count_pair.simps[simp del]

lemma ClimbingStairsCount_int_range_upto_45__loop_transition:
  "0 \<le> n \<Longrightarrow> n \<le> 45 \<Longrightarrow> ClimbingStairsCount n result \<Longrightarrow>
   result \<le> 2147483647"
proof -
  assume N: "0 \<le> n" "n \<le> 45" and C: "ClimbingStairsCount n result"
  have nonneg: "0 \<le> ClimbingWays k" for k by (simp add: ClimbingWays_enum_length)
  have mono: "ClimbingWays (int k) \<le> ClimbingWays (int (Suc k))" for k
  proof (cases k)
    case 0 then show ?thesis by (simp add: ClimbingWays_zero ClimbingWays_one)
  next
    case (Suc l)
    have R: "ClimbingWays (int l + 2) = ClimbingWays (int l + 1) + ClimbingWays (int l)"
      by (rule ClimbingWays_next) simp
    have L: "ClimbingWays (int l + 1) \<le> ClimbingWays (int l + 2)"
      using R nonneg[of "int l"] by linarith
    show ?thesis using L Suc by (simp add: add.commute)
  qed
  have bound: "ClimbingWays (int (nat n)) \<le> ClimbingWays (int 45)"
  proof (rule lift_Suc_mono_le[where f="\<lambda>k. ClimbingWays (int k)"])
    show "\<And>k. ClimbingWays (int k) \<le> ClimbingWays (int (Suc k))" by (rule mono)
    show "nat n \<le> 45" using N by simp
  qed
  have V45: "ClimbingWays 45 = 1836311903"
  proof -
    have P0: "climbing_count_pair 0 = (1, 1)" by (rule climbing_count_pair.simps(1))
    have P1: "climbing_count_pair 1 = (1, 2)"
    proof -
      have I: "(1::nat) = Suc 0" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P0 fst_conv snd_conv; simp)
    qed
    have P2: "climbing_count_pair 2 = (2, 3)"
    proof -
      have I: "(2::nat) = Suc 1" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P1 fst_conv snd_conv; simp)
    qed
    have P3: "climbing_count_pair 3 = (3, 5)"
    proof -
      have I: "(3::nat) = Suc 2" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P2 fst_conv snd_conv; simp)
    qed
    have P4: "climbing_count_pair 4 = (5, 8)"
    proof -
      have I: "(4::nat) = Suc 3" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P3 fst_conv snd_conv; simp)
    qed
    have P5: "climbing_count_pair 5 = (8, 13)"
    proof -
      have I: "(5::nat) = Suc 4" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P4 fst_conv snd_conv; simp)
    qed
    have P6: "climbing_count_pair 6 = (13, 21)"
    proof -
      have I: "(6::nat) = Suc 5" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P5 fst_conv snd_conv; simp)
    qed
    have P7: "climbing_count_pair 7 = (21, 34)"
    proof -
      have I: "(7::nat) = Suc 6" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P6 fst_conv snd_conv; simp)
    qed
    have P8: "climbing_count_pair 8 = (34, 55)"
    proof -
      have I: "(8::nat) = Suc 7" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P7 fst_conv snd_conv; simp)
    qed
    have P9: "climbing_count_pair 9 = (55, 89)"
    proof -
      have I: "(9::nat) = Suc 8" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P8 fst_conv snd_conv; simp)
    qed
    have P10: "climbing_count_pair 10 = (89, 144)"
    proof -
      have I: "(10::nat) = Suc 9" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P9 fst_conv snd_conv; simp)
    qed
    have P11: "climbing_count_pair 11 = (144, 233)"
    proof -
      have I: "(11::nat) = Suc 10" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P10 fst_conv snd_conv; simp)
    qed
    have P12: "climbing_count_pair 12 = (233, 377)"
    proof -
      have I: "(12::nat) = Suc 11" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P11 fst_conv snd_conv; simp)
    qed
    have P13: "climbing_count_pair 13 = (377, 610)"
    proof -
      have I: "(13::nat) = Suc 12" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P12 fst_conv snd_conv; simp)
    qed
    have P14: "climbing_count_pair 14 = (610, 987)"
    proof -
      have I: "(14::nat) = Suc 13" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P13 fst_conv snd_conv; simp)
    qed
    have P15: "climbing_count_pair 15 = (987, 1597)"
    proof -
      have I: "(15::nat) = Suc 14" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P14 fst_conv snd_conv; simp)
    qed
    have P16: "climbing_count_pair 16 = (1597, 2584)"
    proof -
      have I: "(16::nat) = Suc 15" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P15 fst_conv snd_conv; simp)
    qed
    have P17: "climbing_count_pair 17 = (2584, 4181)"
    proof -
      have I: "(17::nat) = Suc 16" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P16 fst_conv snd_conv; simp)
    qed
    have P18: "climbing_count_pair 18 = (4181, 6765)"
    proof -
      have I: "(18::nat) = Suc 17" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P17 fst_conv snd_conv; simp)
    qed
    have P19: "climbing_count_pair 19 = (6765, 10946)"
    proof -
      have I: "(19::nat) = Suc 18" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P18 fst_conv snd_conv; simp)
    qed
    have P20: "climbing_count_pair 20 = (10946, 17711)"
    proof -
      have I: "(20::nat) = Suc 19" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P19 fst_conv snd_conv; simp)
    qed
    have P21: "climbing_count_pair 21 = (17711, 28657)"
    proof -
      have I: "(21::nat) = Suc 20" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P20 fst_conv snd_conv; simp)
    qed
    have P22: "climbing_count_pair 22 = (28657, 46368)"
    proof -
      have I: "(22::nat) = Suc 21" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P21 fst_conv snd_conv; simp)
    qed
    have P23: "climbing_count_pair 23 = (46368, 75025)"
    proof -
      have I: "(23::nat) = Suc 22" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P22 fst_conv snd_conv; simp)
    qed
    have P24: "climbing_count_pair 24 = (75025, 121393)"
    proof -
      have I: "(24::nat) = Suc 23" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P23 fst_conv snd_conv; simp)
    qed
    have P25: "climbing_count_pair 25 = (121393, 196418)"
    proof -
      have I: "(25::nat) = Suc 24" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P24 fst_conv snd_conv; simp)
    qed
    have P26: "climbing_count_pair 26 = (196418, 317811)"
    proof -
      have I: "(26::nat) = Suc 25" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P25 fst_conv snd_conv; simp)
    qed
    have P27: "climbing_count_pair 27 = (317811, 514229)"
    proof -
      have I: "(27::nat) = Suc 26" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P26 fst_conv snd_conv; simp)
    qed
    have P28: "climbing_count_pair 28 = (514229, 832040)"
    proof -
      have I: "(28::nat) = Suc 27" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P27 fst_conv snd_conv; simp)
    qed
    have P29: "climbing_count_pair 29 = (832040, 1346269)"
    proof -
      have I: "(29::nat) = Suc 28" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P28 fst_conv snd_conv; simp)
    qed
    have P30: "climbing_count_pair 30 = (1346269, 2178309)"
    proof -
      have I: "(30::nat) = Suc 29" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P29 fst_conv snd_conv; simp)
    qed
    have P31: "climbing_count_pair 31 = (2178309, 3524578)"
    proof -
      have I: "(31::nat) = Suc 30" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P30 fst_conv snd_conv; simp)
    qed
    have P32: "climbing_count_pair 32 = (3524578, 5702887)"
    proof -
      have I: "(32::nat) = Suc 31" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P31 fst_conv snd_conv; simp)
    qed
    have P33: "climbing_count_pair 33 = (5702887, 9227465)"
    proof -
      have I: "(33::nat) = Suc 32" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P32 fst_conv snd_conv; simp)
    qed
    have P34: "climbing_count_pair 34 = (9227465, 14930352)"
    proof -
      have I: "(34::nat) = Suc 33" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P33 fst_conv snd_conv; simp)
    qed
    have P35: "climbing_count_pair 35 = (14930352, 24157817)"
    proof -
      have I: "(35::nat) = Suc 34" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P34 fst_conv snd_conv; simp)
    qed
    have P36: "climbing_count_pair 36 = (24157817, 39088169)"
    proof -
      have I: "(36::nat) = Suc 35" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P35 fst_conv snd_conv; simp)
    qed
    have P37: "climbing_count_pair 37 = (39088169, 63245986)"
    proof -
      have I: "(37::nat) = Suc 36" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P36 fst_conv snd_conv; simp)
    qed
    have P38: "climbing_count_pair 38 = (63245986, 102334155)"
    proof -
      have I: "(38::nat) = Suc 37" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P37 fst_conv snd_conv; simp)
    qed
    have P39: "climbing_count_pair 39 = (102334155, 165580141)"
    proof -
      have I: "(39::nat) = Suc 38" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P38 fst_conv snd_conv; simp)
    qed
    have P40: "climbing_count_pair 40 = (165580141, 267914296)"
    proof -
      have I: "(40::nat) = Suc 39" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P39 fst_conv snd_conv; simp)
    qed
    have P41: "climbing_count_pair 41 = (267914296, 433494437)"
    proof -
      have I: "(41::nat) = Suc 40" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P40 fst_conv snd_conv; simp)
    qed
    have P42: "climbing_count_pair 42 = (433494437, 701408733)"
    proof -
      have I: "(42::nat) = Suc 41" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P41 fst_conv snd_conv; simp)
    qed
    have P43: "climbing_count_pair 43 = (701408733, 1134903170)"
    proof -
      have I: "(43::nat) = Suc 42" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P42 fst_conv snd_conv; simp)
    qed
    have P44: "climbing_count_pair 44 = (1134903170, 1836311903)"
    proof -
      have I: "(44::nat) = Suc 43" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P43 fst_conv snd_conv; simp)
    qed
    have P45: "climbing_count_pair 45 = (1836311903, 2971215073)"
    proof -
      have I: "(45::nat) = Suc 44" by presburger
      show ?thesis
        apply (subst I)
        apply (subst climbing_count_pair.simps(2))
        by (simp only: P44 fst_conv snd_conv; simp)
    qed
    show ?thesis using climbing_count_pair_correct[of 45] P45 by simp
  qed
  have "result \<le> 1836311903" using bound V45 N C by (simp add: ClimbingStairsCount_def)
  then show ?thesis by linarith
qed

end

end
