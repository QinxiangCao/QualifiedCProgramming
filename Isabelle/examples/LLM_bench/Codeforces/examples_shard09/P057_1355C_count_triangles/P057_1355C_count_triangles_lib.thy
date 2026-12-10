theory P057_1355C_count_triangles_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition Pre :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Pre a b c d = True"

abbreviation bounded_card :: "int \<Rightarrow> int \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int" where
  "bounded_card lo hi P \<equiv> Finite_Operations.set_card (finite_Z_range' lo hi P)
    (\<lambda>q. lo \<le> q \<and> q < hi \<and> P q)"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec a b c d out = (let nx = b-a+1; ny = c-b+1; nz = d-c+1 in
    out = bounded_card 0 (nx*ny*nz) (\<lambda>q.
      let x = a + (q div (ny*nz)) mod nx; y = b + (q div nz) mod ny;
          z = c + q mod nz in x+y>z))"

definition TrianglePrefix :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "TrianglePrefix a b c d next acc = (let nx = b-a+1; ny = c-b+1; nz = d-c+1 in
    acc = bounded_card 0 (nx*ny*nz) (\<lambda>q.
      let x = a + (q div (ny*nz)) mod nx; y = b + (q div nz) mod ny;
          z = c + q mod nz in x+y>z \<and> x+y<next))"

definition TriangleContribution :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "TriangleContribution a b c d s =
    max 0 (min b (s-b) - max a (s-c) + 1) * max 0 (min d (s-1) - c + 1)"

lemma enum_card_equation:
  assumes F: "Finite P sourceFP"
  shows "Finite_Operations.set_card sourceFP P = int (card {x. P x})"
  unfolding Finite_Operations.set_card_def
  using Finite.set_sum_equation[OF F, where f="\<lambda>_. 1"]
  by simp

lemma bounded_card_equation:
  "bounded_card lo hi P = int (card {q. lo \<le> q \<and> q < hi \<and> P q})"
  by (rule enum_card_equation[OF finite_Z_range'_valid])

lemma set_card_empty__prefix_initialization:
  fixes P :: "'a \<Rightarrow> bool" and sourceFP :: "'a list"
  assumes FP: "Finite P sourceFP" and E: "\<And>x. \<not> P x"
  shows "Finite_Operations.set_card sourceFP P = 0"
  using E by (simp add: enum_card_equation[OF FP])

lemma triangle_prefix_initial__prefix_initialization:
  assumes "1 \<le> a" "a \<le> b" "b \<le> c" "c \<le> d"
  shows "TrianglePrefix a b c d (a+b) 0"
proof -
  have nx: "0 < b-a+1" and ny: "0 < c-b+1" using assms by linarith+
  have X: "\<And>q. 0 \<le> (q div ((c-b+1)*(d-c+1))) mod (b-a+1)"
    using pos_mod_sign[OF nx] .
  have Y: "\<And>q. 0 \<le> (q div (d-c+1)) mod (c-b+1)"
    using pos_mod_sign[OF ny] .
  have E: "\<And>q. \<not> (0 \<le> q \<and> q < (b-a+1)*(c-b+1)*(d-c+1) \<and>
    (let x = a + (q div ((c-b+1)*(d-c+1))) mod (b-a+1);
         y = b + (q div (d-c+1)) mod (c-b+1); z = c + q mod (d-c+1)
     in x+y>z \<and> x+y<a+b))"
  proof -
    fix q
    show "\<not> (0 \<le> q \<and> q < (b-a+1)*(c-b+1)*(d-c+1) \<and>
      (let x = a + (q div ((c-b+1)*(d-c+1))) mod (b-a+1);
           y = b + (q div (d-c+1)) mod (c-b+1); z = c + q mod (d-c+1)
       in x+y>z \<and> x+y<a+b))"
      using X[of q] Y[of q] by (auto simp only: Let_def; linarith)
  qed
  show ?thesis unfolding TrianglePrefix_def Let_def
    using set_card_empty__prefix_initialization[OF finite_Z_range'_valid E] by simp
qed

lemma set_card_bijection__prefix_transition:
  fixes P :: "'a \<Rightarrow> bool" and Q :: "'b \<Rightarrow> bool"
    and sourceFP :: "'a list" and sourceFQ :: "'b list"
    and f :: "'a \<Rightarrow> 'b" and g :: "'b \<Rightarrow> 'a"
  assumes FP: "Finite P sourceFP" and FQ: "Finite Q sourceFQ"
    and F: "\<And>x. P x \<Longrightarrow> Q (f x)" and G: "\<And>y. Q y \<Longrightarrow> P (g y)"
    and GF: "\<And>x. P x \<Longrightarrow> g (f x) = x"
    and FG: "\<And>y. Q y \<Longrightarrow> f (g y) = y"
  shows "Finite_Operations.set_card sourceFP P = Finite_Operations.set_card sourceFQ Q"
proof -
  have L: "\<forall>x\<in>{x. P x}. g (f x)=x" using GF by simp
  have R: "\<forall>y\<in>{y. Q y}. f (g y)=y" using FG by simp
  have FI: "f ` {x. P x} \<subseteq> {y. Q y}"
  proof
    fix y assume "y \<in> f ` {x. P x}"
    then obtain x where "P x" "y=f x" by auto
    then show "y\<in>{y. Q y}" using F[of x] by simp
  qed
  have GI: "g ` {y. Q y} \<subseteq> {x. P x}"
  proof
    fix x assume "x \<in> g ` {y. Q y}"
    then obtain y where "Q y" "x=g y" by auto
    then show "x\<in>{x. P x}" using G[of y] by simp
  qed
  have B: "bij_betw f {x. P x} {y. Q y}"
    by (rule bij_betw_byWitness[OF L R FI GI])
  show ?thesis unfolding enum_card_equation[OF FP] enum_card_equation[OF FQ]
    using bij_betw_same_card[OF B] by simp
qed

lemma set_card_ext__prefix_transition:
  fixes P Q :: "'a \<Rightarrow> bool" and sourceFP sourceFQ :: "'a list"
  assumes FP: "Finite P sourceFP" and FQ: "Finite Q sourceFQ"
    and E: "\<And>x. P x \<longleftrightarrow> Q x"
  shows "Finite_Operations.set_card sourceFP P = Finite_Operations.set_card sourceFQ Q"
  by (rule set_card_bijection__prefix_transition[OF FP FQ, where f=id and g=id])
    (use E in auto)

lemma Zlength_Zrange__prefix_transition:
  assumes "low \<le> high"
  shows "Zlength (Zrange low high) = high-low"
proof -
  have L: "length (Zrange_aux low n) = n" for n low
    by (induction n arbitrary: low) simp_all
  show ?thesis using assms by (simp add: Zrange_def Zlength_def L)
qed

lemma set_card_Z_rectangle__prefix_transition:
  assumes "xl \<le> xh" "yl \<le> yh"
  shows "Finite_Operations.set_card
    (Finite_prod (finite_Z_range xl xh) (finite_Z_range yl yh)
      (\<lambda>x. xl \<le> x \<and> x < xh) (\<lambda>y. yl \<le> y \<and> y < yh))
    (\<lambda>p. (xl \<le> fst p \<and> fst p < xh) \<and> (yl \<le> snd p \<and> snd p < yh))
    = (xh-xl)*(yh-yl)"
proof -
  have E: "{p. (xl \<le> fst p \<and> fst p < xh) \<and> (yl \<le> snd p \<and> snd p < yh)} =
    {xl..<xh} \<times> {yl..<yh}" by auto
  have FP: "Finite (\<lambda>p. (xl \<le> fst p \<and> fst p < xh) \<and> (yl \<le> snd p \<and> snd p < yh))
    (Finite_prod (finite_Z_range xl xh) (finite_Z_range yl yh)
      (\<lambda>x. xl \<le> x \<and> x < xh) (\<lambda>y. yl \<le> y \<and> y < yh))"
    by (rule Finite_prod_valid[OF finite_Z_range_valid finite_Z_range_valid])
  show ?thesis unfolding enum_card_equation[OF FP] E using assms by simp
qed

lemma mixed_radix_encode_decode__prefix_transition:
  fixes nx ny nz ix iy iz :: int
  assumes "0<nx" "0<ny" "0<nz" "0\<le>ix \<and> ix<nx" "0\<le>iy \<and> iy<ny" "0\<le>iz \<and> iz<nz"
  shows "let q = ix*ny*nz+iy*nz+iz in
    (0\<le>q \<and> q<nx*ny*nz) \<and> (q div (ny*nz)) mod nx=ix \<and>
    (q div nz) mod ny=iy \<and> q mod nz=iz"
proof -
  have NZ: "0\<le>nz" using assms by linarith
  have NN: "0\<le>ny*nz" using assms by simp
  have IY: "iy+1\<le>ny" using assms by linarith
  have Y: "(iy+1)*nz\<le>ny*nz" by (rule mult_right_mono[OF IY NZ])
  have Y0: "0\<le>iy*nz" using assms by simp
  have R: "0 \<le> iy*nz+iz \<and> iy*nz+iz < ny*nz"
    using Y Y0 assms by (simp add: algebra_simps; linarith)
  have E1: "ix*ny*nz+iy*nz+iz = ix*(ny*nz)+(iy*nz+iz)" by algebra
  have E2: "ix*ny*nz+iy*nz+iz = (ix*ny+iy)*nz+iz" by algebra
  have D1: "(ix*ny*nz+iy*nz+iz) div (ny*nz) = ix"
    by (subst E1) (use assms R in simp)
  have D2: "(ix*ny*nz+iy*nz+iz) div nz = ix*ny+iy"
    by (subst E2) (use assms in simp)
  have M: "(ix*ny*nz+iy*nz+iz) mod nz = iz"
    by (subst E2) (use assms in simp)
  have IX: "ix+1\<le>nx" using assms by linarith
  have I: "(ix+1)*(ny*nz)\<le>nx*(ny*nz)" by (rule mult_right_mono[OF IX NN])
  have I0: "0\<le>ix*(ny*nz)" using assms NN by simp
  have B: "0\<le>ix*ny*nz+iy*nz+iz \<and> ix*ny*nz+iy*nz+iz<nx*ny*nz"
    using I I0 R by (simp add: algebra_simps; linarith)
  show ?thesis using assms B by (simp add: Let_def D1 D2 M mod_add_left_eq)
qed

lemma mixed_radix_decode_encode__prefix_transition:
  fixes nx ny nz q :: int
  assumes N: "0<nx" "0<ny" "0<nz" and Q: "0\<le>q \<and> q<nx*ny*nz"
  shows "((q div (ny*nz)) mod nx)*ny*nz + ((q div nz) mod ny)*nz + q mod nz = q"
proof -
  have P: "0<ny*nz" using N by simp
  have D0: "0\<le>q div (ny*nz)" using Q P by (simp add: pos_imp_zdiv_nonneg_iff)
  have DL: "q div (ny*nz)<nx"
  proof (rule ccontr)
    have QR: "q div (ny*nz)*(ny*nz)+q mod (ny*nz)=q" by (rule div_mult_mod_eq)
    assume "\<not> q div (ny*nz)<nx"
    then have "nx*(ny*nz) \<le> (q div (ny*nz))*(ny*nz)"
      using P by (simp add: mult_right_mono)
    moreover have "0\<le>q mod (ny*nz)" using P by simp
    ultimately show False using Q QR by (simp add: algebra_simps; linarith)
  qed
  have DD: "q div nz div ny = q div (ny*nz)"
  proof -
    have "q div (nz*ny) = q div nz div ny"
      by (rule zdiv_zmult2_eq) (use N in linarith)
    then show ?thesis by (simp only: mult.commute)
  qed
  have E1: "q div nz*nz + q mod nz=q" by (rule div_mult_mod_eq)
  have E2: "(q div nz div ny)*ny + (q div nz) mod ny=q div nz" by (rule div_mult_mod_eq)
  have M: "(q div (ny*nz)) mod nx=q div (ny*nz)"
    by (rule mod_pos_pos_trivial[OF D0 DL])
  have E2': "(q div (ny*nz))*ny+(q div nz) mod ny=q div nz"
    using E2 unfolding DD .
  have R: "(q div (ny*nz))*ny*nz+((q div nz) mod ny)*nz=(q div nz)*nz"
    using arg_cong[OF E2', where f="\<lambda>v. v*nz"] by (simp only: algebra_simps)
  show ?thesis unfolding M using E1 R by linarith
qed

lemma set_card_Z_as_sum__prefix_transition:
  fixes low high :: int and P :: "int \<Rightarrow> bool"
  shows "bounded_card low high P = Finite_Operations.sum (finite_Z_range low high)
    (\<lambda>z. low\<le>z \<and> z<high) (\<lambda>z. if prop_dec (P z) then 1 else 0)"
proof -
  have E: "foldr (\<lambda>_ (n::int). 1+n) (filter P xs) 0 =
      foldr (\<lambda>z n. (if P z then 1 else 0)+n) xs 0" for xs
    by (induction xs) auto
  show ?thesis by (simp add: Finite_Operations.set_card_def Finite_Operations.sum_def
    finite_Z_range'_def finite_Z_range_def prop_dec_def E)
qed

lemma set_card_Z_bounded_disjoint_or__prefix_transition:
  fixes low high :: int and P Q :: "int \<Rightarrow> bool"
  assumes D: "\<And>x. low\<le>x \<and> x<high \<Longrightarrow> \<not> (P x \<and> Q x)"
  shows "bounded_card low high (\<lambda>x. P x \<or> Q x) = bounded_card low high P + bounded_card low high Q"
  unfolding set_card_Z_as_sum__prefix_transition
  by (subst Finite.sum_add[OF finite_Z_range_valid, symmetric])
    (rule Finite.sum_ext[OF finite_Z_range_valid]; use D in \<open>auto simp: prop_dec_def\<close>)

lemma triangle_slice_card__prefix_transition:
  fixes a b c d s :: int
  assumes AB: "1\<le>a \<and> a\<le>b" and BC: "b\<le>c" and CD: "c\<le>d"
    and S: "(a + b \<le> s) \<and> (s \<le> b + c)"
  shows "bounded_card 0 ((b-a+1)*(c-b+1)*(d-c+1))
    (\<lambda>q. let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
      y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1)
      in x+y>z \<and> x+y=s) =
    max 0 (min b (s-b)-max a (s-c)+1) * max 0 (min d (s-1)-c+1)"
proof -
  let ?nx = "b-a+1" and ?ny = "c-b+1" and ?nz = "d-c+1"
  let ?lo = "max a (s-c)" and ?hi = "min b (s-b)"
  let ?zu = "max c (min d (s-1)+1)"
  let ?P = "\<lambda>q. 0\<le>q \<and> q<?nx*?ny*?nz \<and>
      (let x=a+(q div (?ny*?nz)) mod ?nx;
           y=b+(q div ?nz) mod ?ny; z=c+q mod ?nz in x+y>z \<and> x+y=s)"
  let ?Q = "\<lambda>p::int*int. (?lo \<le> fst p \<and> fst p < ?hi+1) \<and> (c \<le> snd p \<and> snd p < ?zu)"
  let ?f = "\<lambda>q. (a+(q div (?ny*?nz)) mod ?nx,c+q mod ?nz)"
  let ?g = "\<lambda>p::int*int. (fst p-a)*?ny*?nz+(s-fst p-b)*?nz+(snd p-c)"
  have N: "0<?nx" "0<?ny" "0<?nz" using AB BC CD by linarith+
  have H: "?lo\<le>?hi" using AB BC S by (auto simp: max_def min_def split: if_splits; linarith)
  have F: "\<And>q. ?P q \<Longrightarrow> ?Q (?f q)"
  proof -
    fix q assume P: "?P q"
    have X: "0\<le>(q div (?ny*?nz)) mod ?nx" "(q div (?ny*?nz)) mod ?nx<?nx"
      using pos_mod_sign[OF N(1)] pos_mod_bound[OF N(1)] by auto
    have Y: "0\<le>(q div ?nz) mod ?ny" "(q div ?nz) mod ?ny<?ny"
      using pos_mod_sign[OF N(2)] pos_mod_bound[OF N(2)] by auto
    have Z: "0\<le>q mod ?nz" "q mod ?nz<?nz"
      using pos_mod_sign[OF N(3)] pos_mod_bound[OF N(3)] by auto
    show "?Q (?f q)" using P X Y Z
      by (auto simp: Let_def max_def min_def split: if_splits; linarith)
  qed
  have R: "\<And>x z. ?Q (x,z) \<Longrightarrow>
    (0 \<le> x-a \<and> x-a < ?nx) \<and> (0 \<le> s-x-b \<and> s-x-b < ?ny) \<and>
    (0 \<le> z-c \<and> z-c < ?nz) \<and> z < s"
    using AB BC CD S by (auto simp: max_def min_def split: if_splits; linarith)
  have G: "\<And>p. ?Q p \<Longrightarrow> ?P (?g p)"
  proof -
    fix p assume Q: "?Q p"
    obtain x z where p: "p=(x,z)" by (cases p) auto
    have B: "0 \<le> x-a \<and> x-a < ?nx" "0 \<le> s-x-b \<and> s-x-b < ?ny" "0 \<le> z-c \<and> z-c < ?nz"
      using R[of x z] Q p by auto
    note E = mixed_radix_encode_decode__prefix_transition[OF N B]
    show "?P (?g p)" using E R[of x z] Q
      by (simp add: p Let_def; linarith)
  qed
  have GF: "\<And>q. ?P q \<Longrightarrow> ?g (?f q)=q"
  proof -
    fix q assume P: "?P q"
    have Q: "0\<le>q \<and> q<?nx*?ny*?nz" using P by auto
    note E = mixed_radix_decode_encode__prefix_transition[OF N Q]
    have SXY: "a+(q div (?ny*?nz)) mod ?nx + (b+(q div ?nz) mod ?ny)=s"
      using P by (auto simp only: Let_def)
    have DY: "s-(a+(q div (?ny*?nz)) mod ?nx)-b=(q div ?nz) mod ?ny"
      using SXY by linarith
    have GE: "?g (?f q) = ((q div (?ny*?nz)) mod ?nx)*?ny*?nz +
      ((q div ?nz) mod ?ny)*?nz+q mod ?nz"
      by (simp add: DY)
    show "?g (?f q)=q" using GE E by simp
  qed
  have FG: "\<And>p. ?Q p \<Longrightarrow> ?f (?g p)=p"
  proof -
    fix p assume Q: "?Q p"
    obtain x z where p: "p=(x,z)" by (cases p) auto
    have B: "0 \<le> x-a \<and> x-a < ?nx" "0 \<le> s-x-b \<and> s-x-b < ?ny" "0 \<le> z-c \<and> z-c < ?nz"
      using R[of x z] Q p by auto
    note E = mixed_radix_encode_decode__prefix_transition[OF N B]
    show "?f (?g p)=p" using E by (simp add: p Let_def)
  qed
  have EQ: "Finite_Operations.set_card
      (finite_Z_range' 0 (?nx*?ny*?nz) (\<lambda>q.
        let x=a+(q div (?ny*?nz)) mod ?nx; y=b+(q div ?nz) mod ?ny; z=c+q mod ?nz
        in x+y>z \<and> x+y=s)) ?P =
      Finite_Operations.set_card
        (Finite_prod (finite_Z_range ?lo (?hi+1)) (finite_Z_range c ?zu)
          (\<lambda>x. ?lo \<le> x \<and> x < ?hi+1) (\<lambda>z. c \<le> z \<and> z < ?zu)) ?Q"
    by (rule set_card_bijection__prefix_transition[OF finite_Z_range'_valid
      Finite_prod_valid[OF finite_Z_range_valid finite_Z_range_valid] F G GF FG])
  have C: "c\<le>?zu" by simp
  have B: "?lo\<le>?hi+1" using H by linarith
  have Z: "?zu-c = max 0 (min d (s-1)-c+1)"
    by (auto simp: max_def split: if_splits; linarith)
  have HL: "0 \<le> ?hi-?lo+1" using H by linarith
  have MX: "max 0 (?hi-?lo+1)=?hi-?lo+1" using HL by simp
  show ?thesis unfolding EQ set_card_Z_rectangle__prefix_transition[OF B C] Z MX
    by (simp add: algebra_simps)
qed

lemma triangle_prefix_step__prefix_transition:
  fixes a b c d s total :: int
  assumes AB: "1\<le>a \<and> a\<le>b" and BC: "b\<le>c" and CD: "c\<le>d"
    and S: "(a + b \<le> s) \<and> (s \<le> b + c)" and P: "TrianglePrefix a b c d s total"
  shows "TrianglePrefix a b c d (s+1) (total+TriangleContribution a b c d s)"
proof -
  let ?N = "(b-a+1)*(c-b+1)*(d-c+1)"
  let ?O = "\<lambda>q. let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
    y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1) in x+y>z \<and> x+y < s"
  let ?L = "\<lambda>q. let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
    y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1) in x+y>z \<and> x+y=s"
  have D: "\<And>q. 0\<le>q \<and> q<?N \<Longrightarrow> \<not> (?O q \<and> ?L q)"
    by (simp only: Let_def; linarith)
  have E: "(\<lambda>q. let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
    y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1) in x+y>z \<and> x+y < s+1)
    = (\<lambda>q. ?O q \<or> ?L q)"
    by (rule ext; auto simp only: Let_def; linarith)
  have NC: "bounded_card 0 ?N
    (\<lambda>q. let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
      y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1) in x+y>z \<and> x+y < s+1)
    = bounded_card 0 ?N ?O + bounded_card 0 ?N ?L"
  proof -
    note NE = arg_cong[OF E, where f="bounded_card 0 ?N"]
    have U: "bounded_card 0 ?N (\<lambda>q. ?O q \<or> ?L q) =
      bounded_card 0 ?N ?O + bounded_card 0 ?N ?L"
      by (rule set_card_Z_bounded_disjoint_or__prefix_transition[OF D])
    show ?thesis using NE U by linarith
  qed
  have OLD: "total=bounded_card 0 ?N ?O"
    using P unfolding TrianglePrefix_def Let_def .
  have SL: "bounded_card 0 ?N ?L=TriangleContribution a b c d s"
    unfolding TriangleContribution_def
    by (rule triangle_slice_card__prefix_transition[OF AB BC CD S])
  show ?thesis unfolding TrianglePrefix_def Let_def
    using OLD[unfolded Let_def] NC[unfolded Let_def] SL[unfolded Let_def] by linarith
qed

lemma triangle_prefix_complete__final_result:
  fixes a b c d s total :: int
  assumes "1\<le>a" "a\<le>b" "b\<le>c" "c\<le>d" "b+c < s"
    and P: "TrianglePrefix a b c d s total"
  shows "Spec a b c d total"
proof -
  have N: "0<b-a+1" "0<c-b+1" using assms by linarith+
  have X: "\<And>q. (q div ((c-b+1)*(d-c+1))) mod (b-a+1)<b-a+1"
    using pos_mod_bound[OF N(1)] .
  have Y: "\<And>q. (q div (d-c+1)) mod (c-b+1)<c-b+1"
    using pos_mod_bound[OF N(2)] .
  have E: "(\<lambda>q. let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
    y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1) in x+y>z \<and> x+y < s)
    = (\<lambda>q. let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
    y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1) in x+y>z)"
  proof (rule ext)
    fix q
    show "(let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
      y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1) in x+y>z \<and> x+y < s)
      = (let x=a+(q div ((c-b+1)*(d-c+1))) mod (b-a+1);
      y=b+(q div (d-c+1)) mod (c-b+1); z=c+q mod (d-c+1) in x+y>z)"
      using X[of q] Y[of q] assms(5) by (auto simp only: Let_def; linarith)
  qed
  note CE = arg_cong[OF E, where f="bounded_card 0 ((b-a+1)*(c-b+1)*(d-c+1))"]
  show ?thesis unfolding Spec_def Let_def
    using P[unfolded TrianglePrefix_def Let_def] CE[unfolded Let_def] by linarith
qed

end
