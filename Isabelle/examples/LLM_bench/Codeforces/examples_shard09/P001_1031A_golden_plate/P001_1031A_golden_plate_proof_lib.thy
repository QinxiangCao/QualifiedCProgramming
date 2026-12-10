theory P001_1031A_golden_plate_proof_lib imports P001_1031A_golden_plate_goal begin

lemma rectangle_card__ring_count:
  fixes a b c d :: int
  assumes "a \<le> b" "c \<le> d"
  shows "int (card ({a..<b} \<times> {c..<d})) = (b-a)*(d-c)"
  using assms by (simp add: card_cartesian_product)

lemma one_ring_card__ring_count:
  fixes w h i :: int
  assumes i: "0 \<le> i" and w: "4*i+3 \<le> w" and h: "4*i+3 \<le> h"
  shows "int (card {(r,c). ((r=2*i \<or> r=w-1-2*i) \<and> 2*i\<le>c \<and> c<h-2*i) \<or>
     ((c=2*i \<or> c=h-1-2*i) \<and> 2*i\<le>r \<and> r<w-2*i)})
    = 2*(w+h)-16*i-4"
proof -
  let ?A = "{2*i..<w-2*i} \<times> {2*i..<h-2*i}"
  let ?B = "{2*i+1..<w-2*i-1} \<times> {2*i+1..<h-2*i-1}"
  have eq: "{(r,c). ((r=2*i \<or> r=w-1-2*i) \<and> 2*i\<le>c \<and> c<h-2*i) \<or>
     ((c=2*i \<or> c=h-1-2*i) \<and> 2*i\<le>r \<and> r<w-2*i)} = ?A - ?B"
    using w h by (auto; linarith)
  have sub: "?B \<subseteq> ?A" by auto
  have ab: "2*i \<le> w-2*i" "2*i \<le> h-2*i"
    "2*i+1 \<le> w-2*i-1" "2*i+1 \<le> h-2*i-1"
    using w h by linarith+
  have ca: "int (card ?A) = (w-4*i)*(h-4*i)"
    using rectangle_card__ring_count[OF ab(1,2)] by (simp add: algebra_simps)
  have cb: "int (card ?B) = (w-4*i-2)*(h-4*i-2)"
    using rectangle_card__ring_count[OF ab(3,4)] by (simp add: algebra_simps)
  have fa: "finite ?A" and fb: "finite ?B" by simp_all
  have le: "card ?B \<le> card ?A" by (rule card_mono[OF fa sub])
  have "int (card (?A - ?B)) = int (card ?A) - int (card ?B)"
    using card_Diff_subset[OF fb sub] le by (simp only: of_nat_diff)
  then show ?thesis unfolding eq using ca cb by algebra
qed

lemma numbering_card__ring_count:
  fixes w h :: int and S :: "(int \<times> int) set"
  assumes w: "0 < w" and h: "0 < h"
    and sub: "S \<subseteq> {0..<w} \<times> {0..<h}"
  shows "card {z. 0\<le>z \<and> z<w*h \<and> (z div h,z mod h) \<in> S} = card S"
proof -
  let ?N = "{z. 0\<le>z \<and> z<w*h \<and> (z div h,z mod h) \<in> S}"
  let ?f = "\<lambda>z. (z div h,z mod h)"
  have inj: "inj_on ?f ?N"
    unfolding inj_on_def
    by (metis Pair_inject div_mult_mod_eq)
  have enc: "\<And>r c. (r,c) \<in> S \<Longrightarrow> r*h+c \<in> ?N"
  proof -
    fix r c assume rc: "(r,c) \<in> S"
    have b: "0\<le>r" "r<w" "0\<le>c" "c<h" using sub rc by auto
    have p: "0\<le>r*h" using b h by simp
    have rw: "r+1\<le>w" using b by linarith
    have hn: "0\<le>h" using h by linarith
    have q: "(r+1)*h \<le> w*h" by (rule mult_right_mono[OF rw hn])
    have z: "0\<le>r*h+c" "r*h+c<w*h" using b p q by (simp add: algebra_simps; linarith)+
    have dec: "(r*h+c) div h=r" "(r*h+c) mod h=c"
      using h b by (simp_all add: add.commute)
    show "r*h+c \<in> ?N" using z dec rc by simp
  qed
  have image: "?f ` ?N = S"
  proof
    show "?f ` ?N \<subseteq> S" by auto
    show "S \<subseteq> ?f ` ?N"
    proof
      fix x assume x: "x\<in>S"
      obtain r c where xc: "x=(r,c)" by (cases x) auto
      have b: "0\<le>c" "c<h" using sub x xc by auto
      have "?f (r*h+c) = x" using h b xc by (simp add: add.commute)
      moreover have "r*h+c \<in> ?N" using enc x xc by blast
      ultimately show "x \<in> ?f ` ?N" by blast
    qed
  qed
  show ?thesis using card_image[OF inj] image by simp
qed

lemma ring_pairs_finite__ring_count:
  "finite {(r,c). RingCell w h k r c}"
proof -
  have sub: "{(r,c). RingCell w h k r c} \<subseteq> {0..<w} \<times> {0..<h}"
    unfolding RingCell_def by auto
  show ?thesis using finite_subset[OF sub] by simp
qed

lemma ring_pairs_card__ring_count:
  fixes w h :: int and n :: nat
  assumes w: "3\<le>w" and h: "3\<le>h" and bound: "4*int n\<le>min w h+1"
  shows "int (card {(r,c). RingCell w h (int n) r c}) =
    2*int n*(w+h-2)-8*int n*(int n-1)"
using bound
proof (induction n)
  case 0
  have empty: "{(r,c). RingCell w h 0 r c} = {}"
    unfolding RingCell_def by auto
  show ?case by (simp add: empty)
next
  case (Suc n)
  let ?j = "int n"
  let ?A = "{(r,c). RingCell w h ?j r c}"
  let ?R = "{(r,c). ((r=2*?j \<or> r=w-1-2*?j) \<and> 2*?j\<le>c \<and> c<h-2*?j) \<or>
     ((c=2*?j \<or> c=h-1-2*?j) \<and> 2*?j\<le>r \<and> r<w-2*?j)}"
  have b1: "4*?j+4\<le>min w h+1" using Suc.prems by (simp add: algebra_simps)
  have nb: "4*?j\<le>min w h+1" using b1 by linarith
  have wb: "4*?j+3\<le>w" and hb: "4*?j+3\<le>h"
    using b1 min.cobounded1[of w h] min.cobounded2[of w h] by linarith+
  have j: "0\<le>?j" by simp
  have rb: "?R \<subseteq> {0..<w} \<times> {0..<h}"
    using j wb hb by (auto; linarith)
  have rf: "finite ?R" using finite_subset[OF rb] by simp
  have step: "\<And>i::int. i<?j+1 \<longleftrightarrow> i<?j \<or> i=?j"
    by presburger
  have exsplit: "\<And>P::int\<Rightarrow>bool. (\<exists>i. 0\<le>i \<and> i<?j+1 \<and> P i) \<longleftrightarrow>
    (\<exists>i. 0\<le>i \<and> i<?j \<and> P i) \<or> P ?j"
    by (simp only: step conj_disj_distribR conj_disj_distribL ex_disj_distrib; simp add: j)
  have union: "{(r,c). RingCell w h (int (Suc n)) r c} = ?A \<union> ?R"
  proof (rule set_eqI)
    fix p :: "int \<times> int"
    obtain r c where p: "p=(r,c)" by (cases p) auto
    let ?B = "0\<le>r \<and> r<w \<and> 0\<le>c \<and> c<h"
    let ?C = "\<lambda>i::int. ((r=2*i \<or> r=w-1-2*i) \<and> 2*i\<le>c \<and> c<h-2*i) \<or>
      ((c=2*i \<or> c=h-1-2*i) \<and> 2*i\<le>r \<and> r<w-2*i)"
    let ?E = "\<exists>i. 0\<le>i \<and> i<?j \<and> ?C i"
    let ?T = "?C ?j"
    have succ: "int (Suc n)=?j+1" by simp
    have new: "p \<in> {(r,c). RingCell w h (int (Suc n)) r c} \<longleftrightarrow> ?B \<and> (?E \<or> ?T)"
      by (simp only: p mem_Collect_eq case_prod_conv RingCell_def succ exsplit conj_assoc)
    have old: "p \<in> ?A \<longleftrightarrow> ?B \<and> ?E"
      by (simp only: p mem_Collect_eq case_prod_conv RingCell_def conj_assoc)
    have rim: "p \<in> ?R \<longleftrightarrow> ?T"
      by (simp only: p mem_Collect_eq case_prod_conv)
    have bounds: "?T \<Longrightarrow> ?B"
    proof -
      assume t: "?T"
      have pr: "p\<in>?R" using rim t by (rule iffD2)
      have "p\<in>{0..<w} \<times> {0..<h}" by (rule subsetD[OF rb pr])
      then show ?B by (simp add: p)
    qed
    have boolean: "(?B \<and> (?E \<or> ?T)) \<longleftrightarrow> ((?B \<and> ?E) \<or> ?T)"
    proof (cases "?T")
      case True
      have b: "?B" by (rule bounds[OF True])
      show ?thesis by (simp only: True b HOL.simp_thms)
    next
      case False
      show ?thesis by (simp only: False HOL.simp_thms)
    qed
    show "p\<in>{(r,c). RingCell w h (int (Suc n)) r c} \<longleftrightarrow> p\<in>?A\<union>?R"
      using boolean by (simp only: new Un_iff old rim)
  qed
  have disjoint: "?A \<inter> ?R = {}"
    unfolding RingCell_def using j wb hb
    by (auto; linarith)
  have card: "int (card (?A \<union> ?R)) = int (card ?A) + int (card ?R)"
    using card_Un_disjoint[OF ring_pairs_finite__ring_count rf disjoint] by simp
  have rc: "int (card ?R) = 2*(w+h)-16*?j-4"
    by (rule one_ring_card__ring_count[OF j wb hb])
  show ?case unfolding union
    by (simp only: card Suc.IH[OF nb] rc of_nat_Suc; algebra)
qed

lemma rings_card__ring_count:
  fixes w h k :: int
  assumes w: "3\<le>w" and h: "3\<le>h" and k: "0\<le>k" and b: "4*k\<le>min w h+1"
  shows "int (card {z. 0\<le>z \<and> z<w*h \<and> RingCell w h k (z div h) (z mod h)}) =
    2*k*(w+h-2)-8*k*(k-1)"
proof -
  have wp: "0<w" and hp: "0<h" using w h by linarith+
  have sub: "{(r,c). RingCell w h k r c} \<subseteq> {0..<w} \<times> {0..<h}"
    unfolding RingCell_def by auto
  have eq: "card {z. 0\<le>z \<and> z<w*h \<and> RingCell w h k (z div h) (z mod h)} =
     card {(r,c). RingCell w h k r c}"
    using numbering_card__ring_count[OF wp hp sub] by simp
  show ?thesis unfolding eq
    using ring_pairs_card__ring_count[OF w h, of "nat k"] k b by simp
qed

lemma golden_plate_spec__ring_count:
  fixes w h k :: int
  assumes "3\<le>w" "3\<le>h" "0\<le>k" "4*k\<le>min w h+1"
  shows "Spec w h k (2*k*(w+h-2)-8*k*(k-1))"
  using rings_card__ring_count[OF assms] by (simp add: Spec_card)
end
