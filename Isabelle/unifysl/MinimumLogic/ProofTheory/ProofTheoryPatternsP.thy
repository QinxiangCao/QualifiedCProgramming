theory ProofTheoryPatternsP
  imports "./RewriteClass"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/ProofTheory/ProofTheoryPatternsP.v
  Rocq SHA-256: 06BC2E56DE7FEE83FC92754D43D5475573B102C518BB39A57932D9CE9E21C1D3
  Lean: Lean/unifysl/Unifysl/MinimumLogic/ProofTheory/ProofTheoryPatternsP.lean
  Lean SHA-256: 77CFD1CCE7F9020D3AA45A205D5F6EF10FC4A6EAA841DF6409A315B40BA8F791
\<close>

locale Adjointness = MinimumProvable_Operations impp provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool"
    and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and funcp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes adjoint: "\<And>x y z. (\<turnstile>\<^sub>p (prodp x y \<longrightarrow>\<^sub>p z)) \<longleftrightarrow>
    (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p funcp y z))"

locale Commutativity = MinimumProvable_Operations impp provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool"
    and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes prodp_comm_impp: "\<And>x y. (\<turnstile>\<^sub>p (prodp x y \<longrightarrow>\<^sub>p prodp y x))"

locale Monotonicity = MinimumProvable_Operations impp provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool"
    and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes prodp_mono: "\<And>x1 y1 x2 y2.
    (\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)) \<Longrightarrow> (\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)) \<Longrightarrow>
    (\<turnstile>\<^sub>p (prodp x1 y1 \<longrightarrow>\<^sub>p prodp x2 y2))"

locale Associativity = MinimumProvable_Operations impp provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool"
    and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes prodp_assoc1: "\<And>x y z.
      (\<turnstile>\<^sub>p (prodp x (prodp y z) \<longrightarrow>\<^sub>p prodp (prodp x y) z))"
    and prodp_assoc2: "\<And>x y z.
      (\<turnstile>\<^sub>p (prodp (prodp x y) z \<longrightarrow>\<^sub>p prodp x (prodp y z)))"

locale LeftUnit = MinimumProvable_Operations impp provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool"
    and e :: 'e and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes left_unit1: "\<And>x. (\<turnstile>\<^sub>p (prodp e x \<longrightarrow>\<^sub>p x))"
    and left_unit2: "\<And>x. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p prodp e x))"

locale RightUnit = MinimumProvable_Operations impp provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool"
    and e :: 'e and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes right_unit1: "\<And>x. (\<turnstile>\<^sub>p (prodp x e \<longrightarrow>\<^sub>p x))"
    and right_unit2: "\<And>x. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p prodp x e))"

locale LeftDistr = MinimumProvable_Operations impp provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool"
    and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and sump :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes left_distr1: "\<And>x y z.
      (\<turnstile>\<^sub>p (prodp x (sump y z) \<longrightarrow>\<^sub>p sump (prodp x y) (prodp x z)))"
    and left_distr2: "\<And>x y z.
      (\<turnstile>\<^sub>p (sump (prodp x y) (prodp x z) \<longrightarrow>\<^sub>p prodp x (sump y z)))"

locale RightDistr = MinimumProvable_Operations impp provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool"
    and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and sump :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes right_distr1: "\<And>x y z.
      (\<turnstile>\<^sub>p (prodp (sump y z) x \<longrightarrow>\<^sub>p sump (prodp y x) (prodp z x)))"
    and right_distr2: "\<And>x y z.
      (\<turnstile>\<^sub>p (sump (prodp y x) (prodp z x) \<longrightarrow>\<^sub>p prodp (sump y z) x))"

lemmas adjoint = Adjointness.adjoint
lemmas prodp_comm_impp = Commutativity.prodp_comm_impp
lemmas prodp_mono = Monotonicity.prodp_mono
lemmas prodp_assoc1 = Associativity.prodp_assoc1
lemmas prodp_assoc2 = Associativity.prodp_assoc2
lemmas left_unit1 = LeftUnit.left_unit1
lemmas left_unit2 = LeftUnit.left_unit2
lemmas right_unit1 = RightUnit.right_unit1
lemmas right_unit2 = RightUnit.right_unit2
lemmas left_distr1 = LeftDistr.left_distr1
lemmas left_distr2 = LeftDistr.left_distr2
lemmas right_distr1 = RightDistr.right_distr1
lemmas right_distr2 = RightDistr.right_distr2

context
  fixes impp provable
    and prodp funcp
  assumes AX: "MinimumAxiomatization impp provable"
    and ADJ: "Adjointness impp provable prodp funcp"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


interpretation Adj: Adjointness impp provable prodp funcp by fact

lemma prodp_mono1:
  assumes xy: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
  shows "\<turnstile>\<^sub>p ((prodp x1 y) \<longrightarrow>\<^sub>p (prodp x2 y))"
proof -
  have refl: "\<turnstile>\<^sub>p ((prodp x2 y) \<longrightarrow>\<^sub>p (prodp x2 y))"
    by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have curried: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p (funcp y (prodp x2 y)))"
    using Adj.adjoint[of x2 y "prodp x2 y"] refl by blast
  have "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p (funcp y (prodp x2 y)))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX xy curried])
  then show ?thesis using Adj.adjoint[of x1 y "prodp x2 y"] by blast
qed

lemma funcp_mono2:
  assumes yz: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
  shows "\<turnstile>\<^sub>p ((funcp x y1) \<longrightarrow>\<^sub>p (funcp x y2))"
proof -
  have ev: "\<turnstile>\<^sub>p ((prodp (funcp x y1) x) \<longrightarrow>\<^sub>p y1)"
    using Adj.adjoint[of "funcp x y1" x y1] MinimumAxiomatization.provable_impp_refl[OF AX] by blast
  have to2: "\<turnstile>\<^sub>p ((prodp (funcp x y1) x) \<longrightarrow>\<^sub>p y2)"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX ev yz])
  show ?thesis using Adj.adjoint[of "funcp x y1" x y2] to2 by blast
qed

lemma adjoint_modus_ponens:
  "\<turnstile>\<^sub>p ((prodp (funcp x y) x) \<longrightarrow>\<^sub>p y)"
proof -
  show ?thesis
    using Adj.adjoint[of "funcp x y" x y] MinimumAxiomatization.provable_impp_refl[OF AX] by blast
qed

end

context
  fixes impp provable prodp funcp
  assumes ADJ: "Adjointness impp provable prodp funcp"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation Adj: Adjointness impp provable prodp funcp by fact

lemma adjoint_iter:
  "(\<turnstile>\<^sub>p ((foldl prodp x xs) \<longrightarrow>\<^sub>p y)) \<longleftrightarrow>
    (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (foldr funcp xs y)))"
proof -
  show ?thesis
    by (induct xs arbitrary: x) (simp_all add: Adj.adjoint)
qed

end

context
  fixes impp provable
    and prodp funcp
  assumes AX: "MinimumAxiomatization impp provable"
    and ADJ: "Adjointness impp provable prodp funcp"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


interpretation Adj: Adjointness impp provable prodp funcp by fact

context
  assumes C: "Commutativity impp provable prodp"
begin

interpretation C: Commutativity impp provable prodp by fact

lemma Adjoint2Mono:
  "Monotonicity impp provable prodp"
proof
  fix x1 y1 x2 y2
  assume hx: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" and hy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
  have a: "\<turnstile>\<^sub>p ((prodp x1 y1) \<longrightarrow>\<^sub>p (prodp x2 y1))"
    by (rule prodp_mono1[OF AX ADJ hx])
  have b1: "\<turnstile>\<^sub>p ((prodp x2 y1) \<longrightarrow>\<^sub>p (prodp y1 x2))"
    by (rule C.prodp_comm_impp)
  have b2: "\<turnstile>\<^sub>p ((prodp y1 x2) \<longrightarrow>\<^sub>p (prodp y2 x2))"
    by (rule prodp_mono1[OF AX ADJ hy])
  have b3: "\<turnstile>\<^sub>p ((prodp y2 x2) \<longrightarrow>\<^sub>p (prodp x2 y2))"
    by (rule C.prodp_comm_impp)
  have b: "\<turnstile>\<^sub>p ((prodp x2 y1) \<longrightarrow>\<^sub>p (prodp x2 y2))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX b1],
        rule MinimumAxiomatization.aux_minimun_rule02[OF AX b2 b3])
  show "\<turnstile>\<^sub>p ((prodp x1 y1) \<longrightarrow>\<^sub>p (prodp x2 y2))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a b])
qed

end

context
  assumes M: "Monotonicity impp provable prodp"
begin

interpretation M: Monotonicity impp provable prodp by fact

lemma funcp_mono:
  assumes hx: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)"
    and hy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
  shows "\<turnstile>\<^sub>p ((funcp x1 y1) \<longrightarrow>\<^sub>p (funcp x2 y2))"
proof -
  have refl: "\<turnstile>\<^sub>p ((funcp x1 y1) \<longrightarrow>\<^sub>p (funcp x1 y1))"
    by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have lift: "\<turnstile>\<^sub>p ((prodp (funcp x1 y1) x2) \<longrightarrow>\<^sub>p (prodp (funcp x1 y1) x1))"
    by (rule M.prodp_mono[OF refl hx])
  have ev: "\<turnstile>\<^sub>p ((prodp (funcp x1 y1) x1) \<longrightarrow>\<^sub>p y1)"
    by (rule adjoint_modus_ponens[OF AX ADJ])
  have to_y1: "\<turnstile>\<^sub>p ((prodp (funcp x1 y1) x2) \<longrightarrow>\<^sub>p y1)"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX lift ev])
  have to_y2: "\<turnstile>\<^sub>p ((prodp (funcp x1 y1) x2) \<longrightarrow>\<^sub>p y2)"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX to_y1 hy])
  show ?thesis using Adj.adjoint[of "funcp x1 y1" x2 y2] to_y2 by blast
qed

end

end

text \<open>Rocq Section MonoTheorems.\<close>

context
  fixes impp provable prodp
  assumes M: "Monotonicity impp provable prodp"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation M: Monotonicity impp provable prodp by fact

lemma fold_left_mono:
  assumes lists: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) xs1 xs2"
    and acc: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
  shows "\<turnstile>\<^sub>p ((foldl prodp x1 xs1) \<longrightarrow>\<^sub>p (foldl prodp x2 xs2))"
proof -
  show ?thesis
    using lists acc
  proof (induction arbitrary: x1 x2)
    case Nil
    then show ?case by simp
  next
    case (Cons x xs y ys)
    have step: "\<turnstile>\<^sub>p ((prodp x1 x) \<longrightarrow>\<^sub>p (prodp x2 y))"
      by (rule M.prodp_mono[OF Cons.prems Cons.hyps(1)])
    from Cons.IH[OF step] show ?case by simp
  qed
qed

lemma fold_right_mono:
  assumes lists: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) xs1 xs2"
    and tail: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
  shows "\<turnstile>\<^sub>p ((foldr prodp xs1 x1) \<longrightarrow>\<^sub>p (foldr prodp xs2 x2))"
  using lists tail
proof (induction)
  case Nil
  then show ?case by simp
next
  case (Cons x xs y ys)
  show ?case by simp (rule M.prodp_mono[OF Cons.hyps(1) Cons.IH[OF Cons.prems]])
qed

end

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


context
  fixes prodp
  assumes M: "Monotonicity impp provable prodp"
begin

interpretation M: Monotonicity impp provable prodp by fact

lemma fold_left_mono2:
  assumes xy: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
  shows "\<turnstile>\<^sub>p ((foldl prodp x1 xs) \<longrightarrow>\<^sub>p (foldl prodp x2 xs))"
proof -
  have refls: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) xs xs"
    by (induct xs) (auto intro: MinimumAxiomatization.provable_impp_refl[OF AX])
  show ?thesis by (rule fold_left_mono[OF M refls xy])
qed

lemma fold_right_mono2:
  assumes xy: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
  shows "\<turnstile>\<^sub>p ((foldr prodp xs x1) \<longrightarrow>\<^sub>p (foldr prodp xs x2))"
proof -
  have refls: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) xs xs"
    by (induct xs) (auto intro: MinimumAxiomatization.provable_impp_refl[OF AX])
  show ?thesis by (rule fold_right_mono[OF M refls xy])
qed

text \<open>Rocq Section AssocTheorems, extending the same monotonicity instance.\<close>

context
  fixes e
  assumes A: "Associativity impp provable prodp"
    and LU: "LeftUnit impp provable e prodp"
    and RU: "RightUnit impp provable e prodp"
begin

interpretation A: Associativity impp provable prodp by fact
interpretation LU: LeftUnit impp provable e prodp by fact
interpretation RU: RightUnit impp provable e prodp by fact

lemma assoc_fold_left_cons:
  "\<turnstile>\<^sub>p ((foldl prodp (prodp e x) xs) \<longrightarrow>\<^sub>p (prodp x (foldr prodp xs e)))"
proof (induction xs arbitrary: x)
  case Nil
  have a: "\<turnstile>\<^sub>p ((prodp e x) \<longrightarrow>\<^sub>p x)" by (rule LU.left_unit1)
  have b: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (prodp x e))" by (rule RU.right_unit2)
  show ?case by (simp, rule MinimumAxiomatization.aux_minimun_rule02[OF AX a b])
next
  case (Cons a xs)
  have first: "\<turnstile>\<^sub>p ((prodp (prodp e x) a) \<longrightarrow>\<^sub>p (prodp e (prodp x a)))"
    by (rule A.prodp_assoc2)
  have lifted: "\<turnstile>\<^sub>p ((foldl prodp (prodp (prodp e x) a) xs) \<longrightarrow>\<^sub>p (foldl prodp (prodp e (prodp x a)) xs))"
    by (rule fold_left_mono2[OF first])
  have tail: "\<turnstile>\<^sub>p ((foldl prodp (prodp e (prodp x a)) xs) \<longrightarrow>\<^sub>p (prodp (prodp x a) (foldr prodp xs e)))"
    by (rule Cons.IH)
  have assoc: "\<turnstile>\<^sub>p ((prodp (prodp x a) (foldr prodp xs e)) \<longrightarrow>\<^sub>p (prodp x (prodp a (foldr prodp xs e))))"
    by (rule A.prodp_assoc2)
  show ?case by (simp, rule MinimumAxiomatization.aux_minimun_rule02[OF AX lifted],
      rule MinimumAxiomatization.aux_minimun_rule02[OF AX tail assoc])
qed

lemma assoc_fold_right_cons:
  "\<turnstile>\<^sub>p ((prodp x (foldr prodp xs e)) \<longrightarrow>\<^sub>p (foldl prodp (prodp e x) xs))"
proof (induction xs arbitrary: x)
  case Nil
  have a: "\<turnstile>\<^sub>p ((prodp x e) \<longrightarrow>\<^sub>p x)" by (rule RU.right_unit1)
  have b: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (prodp e x))" by (rule LU.left_unit2)
  show ?case by (simp, rule MinimumAxiomatization.aux_minimun_rule02[OF AX a b])
next
  case (Cons a xs)
  have assoc: "\<turnstile>\<^sub>p ((prodp x (prodp a (foldr prodp xs e))) \<longrightarrow>\<^sub>p (prodp (prodp x a) (foldr prodp xs e)))"
    by (rule A.prodp_assoc1)
  have tail: "\<turnstile>\<^sub>p ((prodp (prodp x a) (foldr prodp xs e)) \<longrightarrow>\<^sub>p (foldl prodp (prodp e (prodp x a)) xs))"
    by (rule Cons.IH)
  have first: "\<turnstile>\<^sub>p ((prodp e (prodp x a)) \<longrightarrow>\<^sub>p (prodp (prodp e x) a))"
    by (rule A.prodp_assoc1)
  have lifted: "\<turnstile>\<^sub>p ((foldl prodp (prodp e (prodp x a)) xs) \<longrightarrow>\<^sub>p (foldl prodp (prodp (prodp e x) a) xs))"
    by (rule fold_left_mono2[OF first])
  show ?case by (simp, rule MinimumAxiomatization.aux_minimun_rule02[OF AX assoc],
      rule MinimumAxiomatization.aux_minimun_rule02[OF AX tail lifted])
qed

lemma assoc_fold_left_fold_right:
  "\<turnstile>\<^sub>p ((foldl prodp e xs) \<longrightarrow>\<^sub>p (foldr prodp xs e))"
  by (cases xs) (auto intro: MinimumAxiomatization.provable_impp_refl[OF AX]
      assoc_fold_left_cons)

lemma assoc_fold_right_fold_left:
  "\<turnstile>\<^sub>p ((foldr prodp xs e) \<longrightarrow>\<^sub>p (foldl prodp e xs))"
  by (cases xs) (auto intro: MinimumAxiomatization.provable_impp_refl[OF AX]
      assoc_fold_right_cons)

lemma assoc_prodp_fold_left:
  "\<turnstile>\<^sub>p ((prodp (foldl prodp e xs1) (foldl prodp e xs2)) \<longrightarrow>\<^sub>p (foldl prodp e (xs1 @ xs2)))"
proof -
  have l1: "\<turnstile>\<^sub>p ((foldl prodp e xs1) \<longrightarrow>\<^sub>p (foldr prodp xs1 e))"
    by (rule assoc_fold_left_fold_right)
  have l2: "\<turnstile>\<^sub>p ((foldl prodp e xs2) \<longrightarrow>\<^sub>p (foldr prodp xs2 e))"
    by (rule assoc_fold_left_fold_right)
  have mono: "\<turnstile>\<^sub>p ((prodp (foldl prodp e xs1) (foldl prodp e xs2)) \<longrightarrow>\<^sub>p (prodp (foldr prodp xs1 e) (foldr prodp xs2 e)))"
    by (rule M.prodp_mono[OF l1 l2])
  have combine: "\<turnstile>\<^sub>p ((prodp (foldr prodp xs1 e) (foldr prodp xs2 e)) \<longrightarrow>\<^sub>p (foldr prodp (xs1 @ xs2) e))"
  proof (induction xs1)
    case Nil
    show ?case by (simp, rule LU.left_unit1)
  next
    case (Cons a xs)
    have a1: "\<turnstile>\<^sub>p ((prodp (prodp a (foldr prodp xs e)) (foldr prodp xs2 e)) \<longrightarrow>\<^sub>p (prodp a (prodp (foldr prodp xs e) (foldr prodp xs2 e))))"
      by (rule A.prodp_assoc2)
    have a2: "\<turnstile>\<^sub>p ((prodp a (prodp (foldr prodp xs e) (foldr prodp xs2 e))) \<longrightarrow>\<^sub>p (prodp a (foldr prodp (xs @ xs2) e)))"
      by (rule M.prodp_mono[OF MinimumAxiomatization.provable_impp_refl[OF AX] Cons.IH])
    have step: "\<turnstile>\<^sub>p ((prodp (prodp a (foldr prodp xs e)) (foldr prodp xs2 e)) \<longrightarrow>\<^sub>p (prodp a (foldr prodp (xs @ xs2) e)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a1 a2])
    from step show ?case by simp
  qed
  have back_step: "\<turnstile>\<^sub>p ((foldr prodp (xs1 @ xs2) e) \<longrightarrow>\<^sub>p (foldl prodp e (xs1 @ xs2)))"
    by (rule assoc_fold_right_fold_left)
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX mono],
      rule MinimumAxiomatization.aux_minimun_rule02[OF AX combine back_step])
qed

lemma assoc_fold_left_app:
  "\<turnstile>\<^sub>p ((foldl prodp e (xs1 @ xs2)) \<longrightarrow>\<^sub>p (prodp (foldl prodp e xs1) (foldl prodp e xs2)))"
proof -
  have left: "\<turnstile>\<^sub>p ((foldl prodp e (xs1 @ xs2)) \<longrightarrow>\<^sub>p (foldr prodp (xs1 @ xs2) e))"
    by (rule assoc_fold_left_fold_right)
  have split: "\<turnstile>\<^sub>p ((foldr prodp (xs1 @ xs2) e) \<longrightarrow>\<^sub>p (prodp (foldr prodp xs1 e) (foldr prodp xs2 e)))"
  proof (induction xs1)
    case Nil
    show ?case by (simp, rule LU.left_unit2)
  next
    case (Cons a xs)
    have a1: "\<turnstile>\<^sub>p ((prodp a (foldr prodp (xs @ xs2) e)) \<longrightarrow>\<^sub>p (prodp a (prodp (foldr prodp xs e) (foldr prodp xs2 e))))"
      by (rule M.prodp_mono[OF MinimumAxiomatization.provable_impp_refl[OF AX] Cons.IH])
    have a2: "\<turnstile>\<^sub>p ((prodp a (prodp (foldr prodp xs e) (foldr prodp xs2 e))) \<longrightarrow>\<^sub>p (prodp (prodp a (foldr prodp xs e)) (foldr prodp xs2 e)))"
      by (rule A.prodp_assoc1)
    have step: "\<turnstile>\<^sub>p ((prodp a (foldr prodp (xs @ xs2) e)) \<longrightarrow>\<^sub>p (prodp (prodp a (foldr prodp xs e)) (foldr prodp xs2 e)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a1 a2])
    from step show ?case by simp
  qed
  have r1: "\<turnstile>\<^sub>p ((foldr prodp xs1 e) \<longrightarrow>\<^sub>p (foldl prodp e xs1))"
    by (rule assoc_fold_right_fold_left)
  have r2: "\<turnstile>\<^sub>p ((foldr prodp xs2 e) \<longrightarrow>\<^sub>p (foldl prodp e xs2))"
    by (rule assoc_fold_right_fold_left)
  have back_step: "\<turnstile>\<^sub>p ((prodp (foldr prodp xs1 e) (foldr prodp xs2 e)) \<longrightarrow>\<^sub>p (prodp (foldl prodp e xs1) (foldl prodp e xs2)))"
    by (rule M.prodp_mono[OF r1 r2])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX left],
      rule MinimumAxiomatization.aux_minimun_rule02[OF AX split back_step])
qed

end

end

text \<open>Rocq Section DistrCommTheorems. The monotone operation is sump.\<close>

context
  fixes prodp
  assumes C: "Commutativity impp provable prodp"
begin
interpretation C: Commutativity impp provable prodp by fact

context
  fixes sump
  assumes M: "Monotonicity impp provable sump"
begin
interpretation M: Monotonicity impp provable sump by fact

lemma LeftDistr2RightDistr:
  assumes L: "LeftDistr impp provable prodp sump"
  shows "RightDistr impp provable prodp sump"
proof -
  interpret L: LeftDistr impp provable prodp sump by fact
  show ?thesis
  proof
    fix x y z
    have a: "\<turnstile>\<^sub>p ((prodp (sump y z) x) \<longrightarrow>\<^sub>p (prodp x (sump y z)))"
      by (rule C.prodp_comm_impp)
    have b: "\<turnstile>\<^sub>p ((prodp x (sump y z)) \<longrightarrow>\<^sub>p (sump (prodp x y) (prodp x z)))" by (rule L.left_distr1)
    have c: "\<turnstile>\<^sub>p ((sump (prodp x y) (prodp x z)) \<longrightarrow>\<^sub>p (sump (prodp y x) (prodp z x)))"
      by (rule M.prodp_mono; rule C.prodp_comm_impp)
    have ab: "\<turnstile>\<^sub>p ((prodp (sump y z) x) \<longrightarrow>\<^sub>p (sump (prodp x y) (prodp x z)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a b])
    show "\<turnstile>\<^sub>p ((prodp (sump y z) x) \<longrightarrow>\<^sub>p (sump (prodp y x) (prodp z x)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX ab c])
    have c': "\<turnstile>\<^sub>p ((sump (prodp y x) (prodp z x)) \<longrightarrow>\<^sub>p (sump (prodp x y) (prodp x z)))"
      by (rule M.prodp_mono; rule C.prodp_comm_impp)
    have b': "\<turnstile>\<^sub>p ((sump (prodp x y) (prodp x z)) \<longrightarrow>\<^sub>p (prodp x (sump y z)))" by (rule L.left_distr2)
    have a': "\<turnstile>\<^sub>p ((prodp x (sump y z)) \<longrightarrow>\<^sub>p (prodp (sump y z) x))"
      by (rule C.prodp_comm_impp)
    have cb: "\<turnstile>\<^sub>p ((sump (prodp y x) (prodp z x)) \<longrightarrow>\<^sub>p (prodp x (sump y z)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX c' b'])
    show "\<turnstile>\<^sub>p ((sump (prodp y x) (prodp z x)) \<longrightarrow>\<^sub>p (prodp (sump y z) x))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX cb a'])
  qed
qed

lemma RightDistr2LeftDistr:
  assumes R: "RightDistr impp provable prodp sump"
  shows "LeftDistr impp provable prodp sump"
proof -
  interpret R: RightDistr impp provable prodp sump by fact
  show ?thesis
  proof
    fix x y z
    have a: "\<turnstile>\<^sub>p ((prodp x (sump y z)) \<longrightarrow>\<^sub>p (prodp (sump y z) x))"
      by (rule C.prodp_comm_impp)
    have b: "\<turnstile>\<^sub>p ((prodp (sump y z) x) \<longrightarrow>\<^sub>p (sump (prodp y x) (prodp z x)))" by (rule R.right_distr1)
    have c: "\<turnstile>\<^sub>p ((sump (prodp y x) (prodp z x)) \<longrightarrow>\<^sub>p (sump (prodp x y) (prodp x z)))"
      by (rule M.prodp_mono; rule C.prodp_comm_impp)
    have ab: "\<turnstile>\<^sub>p ((prodp x (sump y z)) \<longrightarrow>\<^sub>p (sump (prodp y x) (prodp z x)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a b])
    show "\<turnstile>\<^sub>p ((prodp x (sump y z)) \<longrightarrow>\<^sub>p (sump (prodp x y) (prodp x z)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX ab c])
    have c': "\<turnstile>\<^sub>p ((sump (prodp x y) (prodp x z)) \<longrightarrow>\<^sub>p (sump (prodp y x) (prodp z x)))"
      by (rule M.prodp_mono; rule C.prodp_comm_impp)
    have b': "\<turnstile>\<^sub>p ((sump (prodp y x) (prodp z x)) \<longrightarrow>\<^sub>p (prodp (sump y z) x))" by (rule R.right_distr2)
    have a': "\<turnstile>\<^sub>p ((prodp (sump y z) x) \<longrightarrow>\<^sub>p (prodp x (sump y z)))"
      by (rule C.prodp_comm_impp)
    have cb: "\<turnstile>\<^sub>p ((sump (prodp x y) (prodp x z)) \<longrightarrow>\<^sub>p (prodp (sump y z) x))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX c' b'])
    show "\<turnstile>\<^sub>p ((sump (prodp x y) (prodp x z)) \<longrightarrow>\<^sub>p (prodp x (sump y z)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX cb a'])
  qed
qed

end

text \<open>Rocq Section CommForSimpleAssocConstruction.\<close>

context
  assumes M: "Monotonicity impp provable prodp"
begin
interpretation M: Monotonicity impp provable prodp by fact

lemma Build_Associativity1:
  assumes one: "\<And>x y z. (\<turnstile>\<^sub>p ((prodp x (prodp y z)) \<longrightarrow>\<^sub>p (prodp (prodp x y) z)))"
  shows "Associativity impp provable prodp"
proof -
  show ?thesis
  proof
    fix x y z
    show "\<turnstile>\<^sub>p ((prodp x (prodp y z)) \<longrightarrow>\<^sub>p (prodp (prodp x y) z))"
      by (rule one)
    have a: "\<turnstile>\<^sub>p ((prodp (prodp x y) z) \<longrightarrow>\<^sub>p (prodp z (prodp x y)))"
      by (rule C.prodp_comm_impp)
    have b: "\<turnstile>\<^sub>p ((prodp z (prodp x y)) \<longrightarrow>\<^sub>p (prodp z (prodp y x)))"
      by (rule M.prodp_mono[OF MinimumAxiomatization.provable_impp_refl[OF AX] C.prodp_comm_impp])
    have c: "\<turnstile>\<^sub>p ((prodp z (prodp y x)) \<longrightarrow>\<^sub>p (prodp (prodp z y) x))"
      by (rule one)
    have d: "\<turnstile>\<^sub>p ((prodp (prodp z y) x) \<longrightarrow>\<^sub>p (prodp (prodp y z) x))"
      by (rule M.prodp_mono[OF C.prodp_comm_impp MinimumAxiomatization.provable_impp_refl[OF AX]])
    have e: "\<turnstile>\<^sub>p ((prodp (prodp y z) x) \<longrightarrow>\<^sub>p (prodp x (prodp y z)))"
      by (rule C.prodp_comm_impp)
    have ab: "\<turnstile>\<^sub>p ((prodp (prodp x y) z) \<longrightarrow>\<^sub>p (prodp z (prodp y x)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a b])
    have abc: "\<turnstile>\<^sub>p ((prodp (prodp x y) z) \<longrightarrow>\<^sub>p (prodp (prodp z y) x))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX ab c])
    have abcd: "\<turnstile>\<^sub>p ((prodp (prodp x y) z) \<longrightarrow>\<^sub>p (prodp (prodp y z) x))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX abc d])
    show "\<turnstile>\<^sub>p ((prodp (prodp x y) z) \<longrightarrow>\<^sub>p (prodp x (prodp y z)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX abcd e])
  qed
qed

lemma Build_Associativity2:
  assumes two: "\<And>x y z. (\<turnstile>\<^sub>p ((prodp (prodp x y) z) \<longrightarrow>\<^sub>p (prodp x (prodp y z))))"
  shows "Associativity impp provable prodp"
proof -
  show ?thesis
  proof
    fix x y z
    have a: "\<turnstile>\<^sub>p ((prodp x (prodp y z)) \<longrightarrow>\<^sub>p (prodp (prodp y z) x))"
      by (rule C.prodp_comm_impp)
    have b: "\<turnstile>\<^sub>p ((prodp (prodp y z) x) \<longrightarrow>\<^sub>p (prodp (prodp z y) x))"
      by (rule M.prodp_mono[OF C.prodp_comm_impp MinimumAxiomatization.provable_impp_refl[OF AX]])
    have c: "\<turnstile>\<^sub>p ((prodp (prodp z y) x) \<longrightarrow>\<^sub>p (prodp z (prodp y x)))"
      by (rule two)
    have d: "\<turnstile>\<^sub>p ((prodp z (prodp y x)) \<longrightarrow>\<^sub>p (prodp z (prodp x y)))"
      by (rule M.prodp_mono[OF MinimumAxiomatization.provable_impp_refl[OF AX] C.prodp_comm_impp])
    have e: "\<turnstile>\<^sub>p ((prodp z (prodp x y)) \<longrightarrow>\<^sub>p (prodp (prodp x y) z))"
      by (rule C.prodp_comm_impp)
    have ab: "\<turnstile>\<^sub>p ((prodp x (prodp y z)) \<longrightarrow>\<^sub>p (prodp (prodp z y) x))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a b])
    have abc: "\<turnstile>\<^sub>p ((prodp x (prodp y z)) \<longrightarrow>\<^sub>p (prodp z (prodp y x)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX ab c])
    have abcd: "\<turnstile>\<^sub>p ((prodp x (prodp y z)) \<longrightarrow>\<^sub>p (prodp z (prodp x y)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX abc d])
    show "\<turnstile>\<^sub>p ((prodp x (prodp y z)) \<longrightarrow>\<^sub>p (prodp (prodp x y) z))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX abcd e])
    show "\<turnstile>\<^sub>p ((prodp (prodp x y) z) \<longrightarrow>\<^sub>p (prodp x (prodp y z)))"
      by (rule two)
  qed
qed

end

end

end

end
