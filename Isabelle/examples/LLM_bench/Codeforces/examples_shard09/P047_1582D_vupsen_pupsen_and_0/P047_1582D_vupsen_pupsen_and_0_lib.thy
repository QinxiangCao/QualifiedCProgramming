theory P047_1582D_vupsen_pupsen_and_0_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers "HOL.GCD"
begin

definition Pre :: "int list \<Rightarrow> bool" where "Pre a = True"

definition Spec :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Spec a out = (Zlength out = Zlength a \<and> list_all (\<lambda>x. x \<noteq> 0) out \<and>
    foldr (+) (map (\<lambda>q. fst q * snd q) (zip a out)) 0 = 0 \<and>
    foldr (+) (map abs out) 0 \<le> 1000000000)"

definition GcdValue :: "int \<Rightarrow> int \<Rightarrow> int" where
  "GcdValue a b = gcd a b"

definition OutputPrefix :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "OutputPrefix a out budget = (Zlength out = Zlength a \<and>
    list_all (\<lambda>x. x \<noteq> 0) out \<and>
    foldr (+) (map (\<lambda>q. fst q * snd q) (zip a out)) 0 = 0 \<and>
    foldr (+) (map abs out) 0 \<le> 10000 * Zlength out + budget)"

lemma gcd_abs_positive__pair_fill:
  fixes a b :: int
  assumes "a \<noteq> 0" "b \<noteq> 0"
  shows "0 < gcd (abs a) (abs b)"
  using assms by simp

lemma pair_output_prefix__pair_fill:
  fixes a b :: int
  assumes "-10000 \<le> a \<and> a \<le> 10000" "a \<noteq> 0"
    "-10000 \<le> b \<and> b \<le> 10000" "b \<noteq> 0"
  shows "OutputPrefix [a,b]
    [zquot b (gcd (abs a) (abs b)), zquot (-a) (gcd (abs a) (abs b))] 0"
proof -
  let ?g = "gcd (abs a) (abs b)"
  have gp: "0 < ?g" using assms by simp
  have da: "?g dvd a" and db: "?g dvd b" by simp_all
  obtain ka where ka: "a = ?g * ka" using da by (elim dvdE)
  obtain kb where kb: "b = ?g * kb" using db by (elim dvdE)
  have quot_mult: "zquot (d*k) d = k" if "0 < d" for d k :: int
    using that unfolding zquot_def
    by (simp add: signed_divide_int_eq_divide_int)
  have qb: "zquot b ?g = kb" using quot_mult[OF gp, of kb] kb by simp
  have qa: "zquot (-a) ?g = -ka"
    using quot_mult[OF gp, of "-ka"] ka by simp
  have na: "ka \<noteq> 0" and nb: "kb \<noteq> 0" using ka kb assms by auto
  have aa: "abs a = ?g * abs ka"
    by (subst ka) (simp only: abs_mult abs_of_pos[OF gp])
  have ab: "abs b = ?g * abs kb"
    by (subst kb) (simp only: abs_mult abs_of_pos[OF gp])
  have one: "(1::int) \<le> ?g" using gp by linarith
  have ma: "abs ka \<le> ?g * abs ka"
    using mult_right_mono[OF one abs_ge_zero[of ka]] by simp
  have mb: "abs kb \<le> ?g * abs kb"
    using mult_right_mono[OF one abs_ge_zero[of kb]] by simp
  have a_bound: "abs a \<le> 10000" and b_bound: "abs b \<le> 10000"
    using assms by (simp_all add: abs_le_iff)
  have ba: "abs ka \<le> 10000" and bb: "abs kb \<le> 10000"
    using aa ab ma mb a_bound b_bound by linarith+
  have cancel: "a * kb + b * -ka = 0"
  proof -
    have ca: "a * kb = (?g*ka)*kb" by (rule arg_cong[OF ka])
    have cb: "b * -ka = (?g*kb)*-ka" by (rule arg_cong[OF kb])
    have both: "a * kb + b * -ka = (?g*ka)*kb + (?g*kb)*-ka"
      by (rule arg_cong2[OF ca cb])
    have zero: "(?g*ka)*kb + (?g*kb)*-ka = 0"
      by (simp add: algebra_simps)
    show ?thesis by (rule trans[OF both zero])
  qed
  have result: "OutputPrefix [a,b] [kb,-ka] 0"
    using na nb ba bb cancel
    by (auto simp: OutputPrefix_def; linarith)
  show ?thesis unfolding qb qa by (rule result)
qed

lemma output_prefix_three_case1__solver_initialization:
  fixes x y z :: int
  assumes "-10000 \<le> x \<and> x \<le> 10000" "x \<noteq> 0"
    "-10000 \<le> y \<and> y \<le> 10000" "y \<noteq> 0"
    "-10000 \<le> z \<and> z \<le> 10000" "z \<noteq> 0" "x+y \<noteq> 0"
  shows "OutputPrefix [x,y,z] [z,z,-(x+y)] 10000"
  using assms by (auto simp: OutputPrefix_def algebra_simps abs_if split: if_splits; linarith)

lemma output_prefix_three_case2__solver_initialization:
  fixes x y z :: int
  assumes "-10000 \<le> x \<and> x \<le> 10000" "x \<noteq> 0"
    "-10000 \<le> y \<and> y \<le> 10000" "y \<noteq> 0"
    "-10000 \<le> z \<and> z \<le> 10000" "z \<noteq> 0" "x+y=0" "x+z \<noteq> 0"
  shows "OutputPrefix [x,y,z] [y,-(x+z),y] 10000"
  using assms by (auto simp: OutputPrefix_def algebra_simps abs_if split: if_splits; linarith)

lemma output_prefix_three_case3__solver_initialization:
  fixes x y z :: int
  assumes "-10000 \<le> x \<and> x \<le> 10000" "x \<noteq> 0"
    "-10000 \<le> y \<and> y \<le> 10000" "y \<noteq> 0"
    "-10000 \<le> z \<and> z \<le> 10000" "z \<noteq> 0" "x+y=0" "x+z=0"
  shows "OutputPrefix [x,y,z] [-(y+z),x,x] 10000"
  using assms by (auto simp: OutputPrefix_def algebra_simps abs_if split: if_splits; linarith)

lemma combine_app__loop_extension:
  fixes l1 l2 :: "'a list" and r1 r2 :: "'b list"
  assumes "length l1 = length r1"
  shows "zip (l1@l2) (r1@r2) = zip l1 r1 @ zip l2 r2"
  using assms by (rule zip_append)

lemma output_prefix_append_pair__loop_extension:
  fixes "values" written pair_out :: "int list" and budget i :: int
  assumes "0 \<le> i" "i+1 < Zlength values"
    "OutputPrefix (sublist 0 i values) written budget"
    "OutputPrefix [Znth i values 0, Znth (i+1) values 0] pair_out 0"
  shows "OutputPrefix (sublist 0 (i+2) values) (written@pair_out) budget"
proof -
  have s1: "sublist 0 (i+2) values = sublist 0 i values @ sublist i (i+2) values"
    by (rule sublist_split; use assms in linarith)
  have s2: "sublist i (i+2) values = sublist i (i+1) values @ sublist (i+1) (i+2) values"
    by (rule sublist_split; use assms in linarith)
  have piece: "sublist 0 (i+2) values = sublist 0 i values @ [Znth i values 0, Znth (i+1) values 0]"
  proof -
    have h1: "sublist i (i+1) values = [Znth i values 0]"
      by (rule sublist_single; use assms in linarith)
    have h2: "sublist (i+1) (i+2) values = [Znth (i+1) values 0]"
      using sublist_single[where n="i+1" and xs="values" and d="0::int"] assms(1,2)
      by (simp add: add.assoc; linarith)
    show ?thesis by (simp only: s1 s2 h1 h2 append_Cons append_Nil)
  qed
  have len: "length (sublist 0 i values) = length written"
    using assms(3) by (simp add: OutputPrefix_def Zlength_def)
  let ?p = "sublist 0 i values"
  let ?q = "[Znth i values 0, Znth (i+1) values 0]"
  have lp: "Zlength written = Zlength ?p"
    and np: "list_all (\<lambda>x. x \<noteq> 0) written"
    and dp: "sum_list (map (\<lambda>q. fst q*snd q) (zip ?p written)) = 0"
    and bp: "sum_list (map abs written) \<le> 10000*Zlength written+budget"
    using assms(3) by (auto simp: OutputPrefix_def sum_list.eq_foldr[symmetric])
  have lq: "Zlength pair_out = Zlength ?q"
    and nq: "list_all (\<lambda>x. x \<noteq> 0) pair_out"
    and dq: "sum_list (map (\<lambda>q. fst q*snd q) (zip ?q pair_out)) = 0"
    and bq: "sum_list (map abs pair_out) \<le> 10000*Zlength pair_out"
    using assms(4) by (auto simp: OutputPrefix_def sum_list.eq_foldr[symmetric])
  have z: "zip (?p@?q) (written@pair_out) = zip ?p written @ zip ?q pair_out"
    by (rule combine_app__loop_extension[OF len])
  have ln: "Zlength (written@pair_out) = Zlength (?p@?q)"
    using lp lq by simp
  have nn: "list_all (\<lambda>x. x \<noteq> 0) (written@pair_out)"
    using np nq by simp
  have dd: "sum_list (map (\<lambda>q. fst q*snd q) (zip (?p@?q) (written@pair_out))) = 0"
    using dp dq by (simp only: z map_append sum_list_append; linarith)
  have bb: "sum_list (map abs (written@pair_out)) \<le> 10000*Zlength (written@pair_out)+budget"
    using bp bq by (simp add: map_append sum_list_append Zlength_app; linarith)
  show ?thesis unfolding OutputPrefix_def piece sum_list.eq_foldr[symmetric]
    using ln nn dd bb by blast
qed

lemma output_prefix_to_spec_by_parity__final_result:
  fixes n :: int and "values" written :: "int list" and i start :: int
  assumes "i+1 \<ge> n" "2 \<le> n" "n \<le> 100000" "n = Zlength values"
    "start=0 \<or> start=3" "start \<le> i" "i \<le> n"
    "zrem n 2 = zrem start 2" "zrem (i-start) 2 = 0"
    "OutputPrefix (sublist 0 i values) written (zquot (10000*start) 3)"
  shows "i=n \<and> Spec values written"
proof -
  have spos: "0 \<le> start" using assms(5) by auto
  have ipos: "0 \<le> i" using spos assms(6) by linarith
  have rem_mod: "zrem a 2 = a mod 2" if "0 \<le> a" for a :: int
    using that unfolding zrem_def signed_modulo_int_def
    by (auto simp: abs_of_nonneg zsgn_def split: if_splits)
  have diffpos: "0 \<le> i-start" using assms(6) by linarith
  have npos: "0 \<le> n" using assms(2) by linarith
  have mods: "n mod 2 = start mod 2" "(i-start) mod 2 = 0"
    using assms(8,9) rem_mod[OF spos] rem_mod[OF diffpos] rem_mod[OF npos]
    by simp_all
  have eq: "i=n" using mods assms(1,2,5,6,7) by presburger
  have full: "sublist 0 i values = values" using eq assms(4) by (simp add: sublist_def Zlength_def)
  have bound: "10000*n + zquot (10000*start) 3 \<le> 1000000000"
    using assms(2,3,5) mods(1)
    by (elim disjE; simp_all add: zquot_pos_pos; presburger)
  show ?thesis using assms(10) eq full bound assms(4)
    by (auto simp: OutputPrefix_def Spec_def)
qed

end
