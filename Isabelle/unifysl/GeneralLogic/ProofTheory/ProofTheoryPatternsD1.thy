theory ProofTheoryPatternsD1
  imports
    "./BasicDeduction"
    "../../lib/List_Func_ext"
begin

text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/ProofTheory/ProofTheoryPatternsD1.v
  Rocq SHA-256: DF49A606FB7CD2E338424C4530BEF7AEDD47CADDB67E887C676CDCED9AB4E20E
  Lean: Lean/unifysl/Unifysl/GeneralLogic/ProofTheory/ProofTheoryPatternsD1.lean
  Lean SHA-256: A773B91B2CC9102A7B7DAAA7A15AA1C81E1F86424A609C6782997E85FBC32423
\<close>

locale Adjointness = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  fixes prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and funcp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes adjoint:
    "\<And>x y z. (prodp x y |-- z) \<longleftrightarrow>
      (x |-- funcp y z)"

locale Commutativity = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  fixes prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes derivable1_prodp_comm:
    "\<And>x y. (prodp x y |-- prodp y x)"

locale Monotonicity = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  fixes prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes prodp_mono:
    "\<And>x1 y1 x2 y2. (x1 |-- x2) \<Longrightarrow> (y1 |-- y2) \<Longrightarrow>
      (prodp x1 y1 |-- prodp x2 y2)"

locale Associativity = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  fixes prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes prodp_assoc1:
      "\<And>x y z. (prodp x (prodp y z) |-- prodp (prodp x y) z)"
    and prodp_assoc2:
      "\<And>x y z. (prodp (prodp x y) z |-- prodp x (prodp y z))"

locale LeftUnit = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  fixes e :: 'e
    and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes left_unit1: "\<And>x. (prodp e x |-- x)"
    and left_unit2: "\<And>x. (x |-- prodp e x)"

locale RightUnit = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  fixes e :: 'e
    and prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes right_unit1: "\<And>x. (prodp x e |-- x)"
    and right_unit2: "\<And>x. (x |-- prodp x e)"

locale LeftDistr = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  fixes prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sump :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes left_distr1:
      "\<And>x y z. (prodp x (sump y z) |-- sump (prodp x y) (prodp x z))"
    and left_distr2:
      "\<And>x y z. (sump (prodp x y) (prodp x z) |-- prodp x (sump y z))"

locale RightDistr = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  fixes prodp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sump :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes right_distr1:
      "\<And>x y z. (prodp (sump y z) x |-- sump (prodp y x) (prodp z x))"
    and right_distr2:
      "\<And>x y z. (sump (prodp y x) (prodp z x) |-- prodp (sump y z) x)"

context
  fixes derivable1 :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool"
    and prodp funcp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
  assumes BD: "BasicDeduction derivable1"
    and Adj: "Adjointness derivable1 prodp funcp"
begin
notation derivable1 (infix "|--" 40)

interpretation BD: BasicDeduction derivable1 by fact
interpretation Adj: Adjointness derivable1 prodp funcp by fact

notation derivable1 (infix "|--" 40)

lemma prodp_mono1:
  assumes xx: "x1 |-- x2"
  shows "prodp x1 y |-- prodp x2 y"
proof -
  have self: "(prodp x2 y) |-- (prodp x2 y)" by (rule BD.derivable1_refl)
  have curry: "x2 |-- (funcp y (prodp x2 y))"
    using self unfolding Adj.adjoint .
  have "x1 |-- (funcp y (prodp x2 y))"
    by (rule BD.derivable1_trans[OF xx curry])
  then show ?thesis unfolding Adj.adjoint .
qed

lemma funcp_mono2:
  assumes yy: "y1 |-- y2"
  shows "funcp x y1 |-- funcp x y2"
proof -
  have self: "(funcp x y1) |-- (funcp x y1)" by (rule BD.derivable1_refl)
  have mp: "(prodp (funcp x y1) x) |-- y1"
    using self unfolding Adj.adjoint .
  have "(prodp (funcp x y1) x) |-- y2"
    by (rule BD.derivable1_trans[OF mp yy])
  then show ?thesis unfolding Adj.adjoint .
qed

lemma adjoint_modus_ponens:
  shows "prodp (funcp x y) x |-- y"
proof -
  show ?thesis unfolding Adj.adjoint by (rule BD.derivable1_refl)
qed

end

context
  fixes derivable1 prodp funcp
  assumes Adj: "Adjointness derivable1 prodp funcp"
begin
interpretation Adj: Adjointness derivable1 prodp funcp by fact
notation derivable1 (infix "|--" 40)

lemma adjoint_iter:
  shows "(foldl prodp x xs |-- y) \<longleftrightarrow>
    (x |-- foldr funcp xs y)"
proof -
  show ?thesis
  proof (induction xs arbitrary: x)
    case Nil
    then show ?case by simp
  next
    case (Cons a xs)
    show ?case by (simp add: Cons.IH Adj.adjoint)
  qed
qed

end

context
  fixes derivable1 :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool"
    and prodp funcp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
  assumes BD: "BasicDeduction derivable1"
    and Adj: "Adjointness derivable1 prodp funcp"
begin
notation derivable1 (infix "|--" 40)

interpretation BD: BasicDeduction derivable1 by fact
interpretation Adj: Adjointness derivable1 prodp funcp by fact

notation derivable1 (infix "|--" 40)

context
  assumes Comm: "Commutativity derivable1 prodp"
begin
interpretation C: Commutativity derivable1 prodp by fact

lemma Adjoint2Mono:
  shows "Monotonicity derivable1 prodp"
proof -
  show ?thesis
  proof
    fix x1 y1 x2 y2
    assume xx: "x1 |-- x2" and yy: "y1 |-- y2"
    have first: "(prodp x1 y1) |-- (prodp x2 y1)"
      by (rule prodp_mono1[OF BD Adj xx])
    have c1: "(prodp x2 y1) |-- (prodp y1 x2)"
      by (rule C.derivable1_prodp_comm)
    have mid: "(prodp y1 x2) |-- (prodp y2 x2)"
      by (rule prodp_mono1[OF BD Adj yy])
    have c2: "(prodp y2 x2) |-- (prodp x2 y2)"
      by (rule C.derivable1_prodp_comm)
    have "(prodp x2 y1) |-- (prodp y2 x2)"
      by (rule BD.derivable1_trans[OF c1 mid])
    then have "(prodp x2 y1) |-- (prodp x2 y2)"
      by (rule BD.derivable1_trans[OF _ c2])
    then show "(prodp x1 y1) |-- (prodp x2 y2)"
      by (rule BD.derivable1_trans[OF first])
  qed
qed

end

context
  assumes Mono: "Monotonicity derivable1 prodp"
begin
interpretation M: Monotonicity derivable1 prodp by fact

lemma funcp_mono:
  assumes xx: "x2 |-- x1"
    and yy: "y1 |-- y2"
  shows "(funcp x1 y1) |-- (funcp x2 y2)"
proof -
  have refl: "(funcp x1 y1) |-- (funcp x1 y1)" by (rule BD.derivable1_refl)
  have step: "(prodp (funcp x1 y1) x2) |-- (prodp (funcp x1 y1) x1)"
    by (rule M.prodp_mono[OF refl xx])
  have mp: "(prodp (funcp x1 y1) x1) |-- y1"
    by (rule adjoint_modus_ponens[OF BD Adj])
  have "(prodp (funcp x1 y1) x2) |-- y1"
    by (rule BD.derivable1_trans[OF step mp])
  then have "(prodp (funcp x1 y1) x2) |-- y2"
    by (rule BD.derivable1_trans[OF _ yy])
  then show ?thesis unfolding Adj.adjoint .
qed

end

end

context
  fixes derivable1 prodp
  assumes Mono: "Monotonicity derivable1 prodp"
begin
notation derivable1 (infix "|--" 40)

interpretation M: Monotonicity derivable1 prodp by fact

lemma fold_left_mono:
  assumes lists: "list_all2 derivable1 xs1 xs2"
    and acc: "x1 |-- x2"
  shows "(foldl prodp x1 xs1) |-- (foldl prodp x2 xs2)"
proof -
  from lists acc show ?thesis
  proof (induction arbitrary: x1 x2)
    case Nil
    then show ?case by simp
  next
    case (Cons a as b bs)
    have "(prodp x1 a) |-- (prodp x2 b)"
      by (rule M.prodp_mono[OF Cons.prems Cons.hyps(1)])
    then show ?case by (simp add: Cons.IH)
  qed
qed

lemma fold_right_mono:
  assumes lists: "list_all2 derivable1 xs1 xs2"
    and acc: "x1 |-- x2"
  shows "(foldr prodp xs1 x1) |-- (foldr prodp xs2 x2)"
proof -
  from lists show ?thesis
  proof induction
    case Nil
    show ?case using acc by simp
  next
    case (Cons a b xs ys)
    show ?case by (simp, rule M.prodp_mono[OF Cons.hyps(1) Cons.IH])
  qed
qed

end

context
  fixes derivable1 :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool"
  assumes BD: "BasicDeduction derivable1"
begin
notation derivable1 (infix "|--" 40)

interpretation BD: BasicDeduction derivable1 by fact

context
  fixes prodp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
  assumes Mono: "Monotonicity derivable1 prodp"
begin
interpretation M: Monotonicity derivable1 prodp by fact

lemma fold_left_mono2:
  assumes xx: "x1 |-- x2"
  shows "(foldl prodp x1 xs) |-- (foldl prodp x2 xs)"
proof -
  have same: "list_all2 derivable1 xs xs"
    by (induction xs) (auto intro: BD.derivable1_refl)
  show ?thesis by (rule fold_left_mono[OF Mono same xx])
qed

lemma fold_right_mono2:
  assumes xx: "x1 |-- x2"
  shows "(foldr prodp xs x1) |-- (foldr prodp xs x2)"
proof -
  have same: "list_all2 derivable1 xs xs"
    by (induction xs) (auto intro: BD.derivable1_refl)
  show ?thesis by (rule fold_right_mono[OF Mono same xx])
qed

context
  fixes e
  assumes Assoc: "Associativity derivable1 prodp"
    and LU: "LeftUnit derivable1 e prodp"
    and RU: "RightUnit derivable1 e prodp"
begin
interpretation A: Associativity derivable1 prodp by fact
interpretation L: LeftUnit derivable1 e prodp by fact
interpretation R: RightUnit derivable1 e prodp by fact

lemma assoc_fold_left_cons:
  shows "(foldl prodp (prodp e x) xs) |-- (prodp x (foldr prodp xs e))"
proof -
  show ?thesis
  proof (induction xs arbitrary: x)
    case Nil
    have "(prodp e x) |-- x" by (rule L.left_unit1)
    then have "(prodp e x) |-- (prodp x e)"
      by (rule BD.derivable1_trans[OF _ R.right_unit2])
    then show ?case by simp
  next
    case (Cons a xs)
    have start: "(prodp (prodp e x) a) |-- (prodp e (prodp x a))"
      by (rule A.prodp_assoc2)
    have lifted: "(foldl prodp (prodp (prodp e x) a) xs) |-- (foldl prodp (prodp e (prodp x a)) xs)"
      by (rule fold_left_mono2[OF start])
    have ih: "(foldl prodp (prodp e (prodp x a)) xs) |-- (prodp (prodp x a) (foldr prodp xs e))"
      by (rule Cons.IH)
    have finish: "(prodp (prodp x a) (foldr prodp xs e)) |-- (prodp x (prodp a (foldr prodp xs e)))"
      by (rule A.prodp_assoc2)
    have "(foldl prodp (prodp (prodp e x) a) xs) |-- (prodp (prodp x a) (foldr prodp xs e))"
      by (rule BD.derivable1_trans[OF lifted ih])
    then show ?case by (simp, rule BD.derivable1_trans[OF _ finish])
  qed
qed

lemma assoc_fold_right_cons:
  shows "(prodp x (foldr prodp xs e)) |-- (foldl prodp (prodp e x) xs)"
proof -
  show ?thesis
  proof (induction xs arbitrary: x)
    case Nil
    have "(prodp x e) |-- x" by (rule R.right_unit1)
    then have "(prodp x e) |-- (prodp e x)"
      by (rule BD.derivable1_trans[OF _ L.left_unit2])
    then show ?case by simp
  next
    case (Cons a xs)
    have start: "(prodp x (prodp a (foldr prodp xs e))) |-- (prodp (prodp x a) (foldr prodp xs e))"
      by (rule A.prodp_assoc1)
    have ih: "(prodp (prodp x a) (foldr prodp xs e)) |-- (foldl prodp (prodp e (prodp x a)) xs)"
      by (rule Cons.IH)
    have seed: "(prodp e (prodp x a)) |-- (prodp (prodp e x) a)"
      by (rule A.prodp_assoc1)
    have lifted: "(foldl prodp (prodp e (prodp x a)) xs) |-- (foldl prodp (prodp (prodp e x) a) xs)"
      by (rule fold_left_mono2[OF seed])
    have "(prodp x (prodp a (foldr prodp xs e))) |-- (foldl prodp (prodp e (prodp x a)) xs)"
      by (rule BD.derivable1_trans[OF start ih])
    then show ?case by (simp, rule BD.derivable1_trans[OF _ lifted])
  qed
qed

lemma assoc_fold_left_fold_right:
  shows "(foldl prodp e xs) |-- (foldr prodp xs e)"
proof (cases xs)
  case Nil
  show ?thesis unfolding Nil by (simp add: BD.derivable1_refl)
next
  case (Cons a as)
  show ?thesis unfolding Cons
    by (simp, rule assoc_fold_left_cons)
qed

lemma assoc_fold_right_fold_left:
  shows "(foldr prodp xs e) |-- (foldl prodp e xs)"
proof (cases xs)
  case Nil
  show ?thesis unfolding Nil by (simp add: BD.derivable1_refl)
next
  case (Cons a as)
  show ?thesis unfolding Cons
    by (simp, rule assoc_fold_right_cons)
qed

lemma assoc_prodp_fold_left:
  shows "(prodp (foldl prodp e xs1) (foldl prodp e xs2)) |-- (foldl prodp e (xs1 @ xs2))"
proof -
  have l1: "(foldl prodp e xs1) |-- (foldr prodp xs1 e)"
    by (rule assoc_fold_left_fold_right)
  have l2: "(foldl prodp e xs2) |-- (foldr prodp xs2 e)"
    by (rule assoc_fold_left_fold_right)
  have to_right: "(prodp (foldl prodp e xs1) (foldl prodp e xs2)) |-- (prodp (foldr prodp xs1 e) (foldr prodp xs2 e))"
    by (rule M.prodp_mono[OF l1 l2])
  have combine: "(prodp (foldr prodp xs1 e) (foldr prodp xs2 e)) |-- (foldr prodp (xs1 @ xs2) e)"
  proof (induction xs1)
    case Nil
    show ?case by (simp, rule L.left_unit1)
  next
    case (Cons a as)
    have a1: "(prodp (prodp a (foldr prodp as e)) (foldr prodp xs2 e)) |-- (prodp a (prodp (foldr prodp as e) (foldr prodp xs2 e)))"
      by (rule A.prodp_assoc2)
    have refl: "a |-- a" by (rule BD.derivable1_refl)
    have a2: "(prodp a (prodp (foldr prodp as e) (foldr prodp xs2 e))) |-- (prodp a (foldr prodp (as @ xs2) e))"
      by (rule M.prodp_mono[OF refl Cons.IH])
    have step: "(prodp (prodp a (foldr prodp as e)) (foldr prodp xs2 e)) |-- (prodp a (foldr prodp (as @ xs2) e))"
      by (rule BD.derivable1_trans[OF a1 a2])
    from step show ?case by simp
  qed
  have back_step: "(foldr prodp (xs1 @ xs2) e) |-- (foldl prodp e (xs1 @ xs2))"
    by (rule assoc_fold_right_fold_left)
  have "(prodp (foldl prodp e xs1) (foldl prodp e xs2)) |-- (foldr prodp (xs1 @ xs2) e)"
    by (rule BD.derivable1_trans[OF to_right combine])
  then show ?thesis by (rule BD.derivable1_trans[OF _ back_step])
qed

lemma assoc_fold_left_app:
  shows "(foldl prodp e (xs1 @ xs2)) |-- (prodp (foldl prodp e xs1) (foldl prodp e xs2))"
proof -
  have front: "(foldl prodp e (xs1 @ xs2)) |-- (foldr prodp (xs1 @ xs2) e)"
    by (rule assoc_fold_left_fold_right)
  have split: "(foldr prodp (xs1 @ xs2) e) |-- (prodp (foldr prodp xs1 e) (foldr prodp xs2 e))"
  proof (induction xs1)
    case Nil
    show ?case by (simp, rule L.left_unit2)
  next
    case (Cons a as)
    have refl: "a |-- a" by (rule BD.derivable1_refl)
    have a1: "(prodp a (foldr prodp (as @ xs2) e)) |-- (prodp a (prodp (foldr prodp as e) (foldr prodp xs2 e)))"
      by (rule M.prodp_mono[OF refl Cons.IH])
    have a2: "(prodp a (prodp (foldr prodp as e) (foldr prodp xs2 e))) |-- (prodp (prodp a (foldr prodp as e)) (foldr prodp xs2 e))"
      by (rule A.prodp_assoc1)
    have step: "(prodp a (foldr prodp (as @ xs2) e)) |-- (prodp (prodp a (foldr prodp as e)) (foldr prodp xs2 e))"
      by (rule BD.derivable1_trans[OF a1 a2])
    from step show ?case by simp
  qed
  have r1: "(foldr prodp xs1 e) |-- (foldl prodp e xs1)"
    by (rule assoc_fold_right_fold_left)
  have r2: "(foldr prodp xs2 e) |-- (foldl prodp e xs2)"
    by (rule assoc_fold_right_fold_left)
  have mapped: "(prodp (foldr prodp xs1 e) (foldr prodp xs2 e)) |-- (prodp (foldl prodp e xs1) (foldl prodp e xs2))"
    by (rule M.prodp_mono[OF r1 r2])
  have "(foldl prodp e (xs1 @ xs2)) |-- (prodp (foldr prodp xs1 e) (foldr prodp xs2 e))"
    by (rule BD.derivable1_trans[OF front split])
  then show ?thesis by (rule BD.derivable1_trans[OF _ mapped])
qed

end

end

context
  fixes prodp
  assumes Comm: "Commutativity derivable1 prodp"
begin
interpretation C: Commutativity derivable1 prodp by fact

context
  fixes sump
  assumes Mono: "Monotonicity derivable1 sump"
begin
interpretation M: Monotonicity derivable1 sump by fact

lemma LeftDistr2RightDistr:
  assumes LD: "LeftDistr derivable1 prodp sump"
  shows "RightDistr derivable1 prodp sump"
proof -
  interpret L: LeftDistr derivable1 prodp sump by fact
  show ?thesis
  proof
    fix x y z
    have a: "(prodp (sump y z) x) |-- (prodp x (sump y z))"
      by (rule C.derivable1_prodp_comm)
    have b: "(prodp x (sump y z)) |-- (sump (prodp x y) (prodp x z))" by (rule L.left_distr1)
    have c: "(sump (prodp x y) (prodp x z)) |-- (sump (prodp y x) (prodp z x))"
      by (rule M.prodp_mono; rule C.derivable1_prodp_comm)
    have "(prodp (sump y z) x) |-- (sump (prodp x y) (prodp x z))"
      by (rule BD.derivable1_trans[OF a b])
    then show "(prodp (sump y z) x) |-- (sump (prodp y x) (prodp z x))"
      by (rule BD.derivable1_trans[OF _ c])
    have c': "(sump (prodp y x) (prodp z x)) |-- (sump (prodp x y) (prodp x z))"
      by (rule M.prodp_mono; rule C.derivable1_prodp_comm)
    have b': "(sump (prodp x y) (prodp x z)) |-- (prodp x (sump y z))" by (rule L.left_distr2)
    have a': "(prodp x (sump y z)) |-- (prodp (sump y z) x)"
      by (rule C.derivable1_prodp_comm)
    have "(sump (prodp y x) (prodp z x)) |-- (prodp x (sump y z))" by (rule BD.derivable1_trans[OF c' b'])
    then show "(sump (prodp y x) (prodp z x)) |-- (prodp (sump y z) x)" by (rule BD.derivable1_trans[OF _ a'])
  qed
qed

lemma RightDistr2LeftDistr:
  assumes RD: "RightDistr derivable1 prodp sump"
  shows "LeftDistr derivable1 prodp sump"
proof -
  interpret R: RightDistr derivable1 prodp sump by fact
  show ?thesis
  proof
    fix x y z
    have a: "(prodp x (sump y z)) |-- (prodp (sump y z) x)"
      by (rule C.derivable1_prodp_comm)
    have b: "(prodp (sump y z) x) |-- (sump (prodp y x) (prodp z x))" by (rule R.right_distr1)
    have c: "(sump (prodp y x) (prodp z x)) |-- (sump (prodp x y) (prodp x z))"
      by (rule M.prodp_mono; rule C.derivable1_prodp_comm)
    have "(prodp x (sump y z)) |-- (sump (prodp y x) (prodp z x))" by (rule BD.derivable1_trans[OF a b])
    then show "(prodp x (sump y z)) |-- (sump (prodp x y) (prodp x z))" by (rule BD.derivable1_trans[OF _ c])
    have c': "(sump (prodp x y) (prodp x z)) |-- (sump (prodp y x) (prodp z x))"
      by (rule M.prodp_mono; rule C.derivable1_prodp_comm)
    have b': "(sump (prodp y x) (prodp z x)) |-- (prodp (sump y z) x)" by (rule R.right_distr2)
    have a': "(prodp (sump y z) x) |-- (prodp x (sump y z))"
      by (rule C.derivable1_prodp_comm)
    have "(sump (prodp x y) (prodp x z)) |-- (prodp (sump y z) x)" by (rule BD.derivable1_trans[OF c' b'])
    then show "(sump (prodp x y) (prodp x z)) |-- (prodp x (sump y z))" by (rule BD.derivable1_trans[OF _ a'])
  qed
qed

end

context
  assumes Mono: "Monotonicity derivable1 prodp"
begin
interpretation M: Monotonicity derivable1 prodp by fact

lemma Build_Associativity1:
  assumes one: "\<And>x y z. ((prodp x (prodp y z)) |-- (prodp (prodp x y) z))"
  shows "Associativity derivable1 prodp"
proof -
  show ?thesis
  proof
    show "\<And>x y z. ((prodp x (prodp y z)) |-- (prodp (prodp x y) z))"
      by (rule one)
    fix x y z
    have s1: "(prodp (prodp x y) z) |-- (prodp z (prodp x y))"
      by (rule C.derivable1_prodp_comm)
    have rz: "z |-- z" by (rule BD.derivable1_refl)
    have s2: "(prodp z (prodp x y)) |-- (prodp z (prodp y x))"
      by (rule M.prodp_mono[OF rz C.derivable1_prodp_comm])
    have s3: "(prodp z (prodp y x)) |-- (prodp (prodp z y) x)"
      by (rule one)
    have rx: "x |-- x" by (rule BD.derivable1_refl)
    have s4: "(prodp (prodp z y) x) |-- (prodp (prodp y z) x)"
      by (rule M.prodp_mono[OF C.derivable1_prodp_comm rx])
    have s5: "(prodp (prodp y z) x) |-- (prodp x (prodp y z))"
      by (rule C.derivable1_prodp_comm)
    have t1: "(prodp (prodp x y) z) |-- (prodp z (prodp y x))"
      by (rule BD.derivable1_trans[OF s1 s2])
    have t2: "(prodp (prodp x y) z) |-- (prodp (prodp z y) x)"
      by (rule BD.derivable1_trans[OF t1 s3])
    have t3: "(prodp (prodp x y) z) |-- (prodp (prodp y z) x)"
      by (rule BD.derivable1_trans[OF t2 s4])
    show "(prodp (prodp x y) z) |-- (prodp x (prodp y z))"
      by (rule BD.derivable1_trans[OF t3 s5])
  qed
qed

lemma Build_Associativity2:
  assumes two: "\<And>x y z. ((prodp (prodp x y) z) |-- (prodp x (prodp y z)))"
  shows "Associativity derivable1 prodp"
proof -
  show ?thesis
  proof
    fix x y z
    have s1: "(prodp x (prodp y z)) |-- (prodp (prodp y z) x)"
      by (rule C.derivable1_prodp_comm)
    have rx: "x |-- x" by (rule BD.derivable1_refl)
    have s2: "(prodp (prodp y z) x) |-- (prodp (prodp z y) x)"
      by (rule M.prodp_mono[OF C.derivable1_prodp_comm rx])
    have s3: "(prodp (prodp z y) x) |-- (prodp z (prodp y x))"
      by (rule two)
    have rz: "z |-- z" by (rule BD.derivable1_refl)
    have s4: "(prodp z (prodp y x)) |-- (prodp z (prodp x y))"
      by (rule M.prodp_mono[OF rz C.derivable1_prodp_comm])
    have s5: "(prodp z (prodp x y)) |-- (prodp (prodp x y) z)"
      by (rule C.derivable1_prodp_comm)
    have t1: "(prodp x (prodp y z)) |-- (prodp (prodp z y) x)"
      by (rule BD.derivable1_trans[OF s1 s2])
    have t2: "(prodp x (prodp y z)) |-- (prodp z (prodp y x))"
      by (rule BD.derivable1_trans[OF t1 s3])
    have t3: "(prodp x (prodp y z)) |-- (prodp z (prodp x y))"
      by (rule BD.derivable1_trans[OF t2 s4])
    show "(prodp x (prodp y z)) |-- (prodp (prodp x y) z)"
      by (rule BD.derivable1_trans[OF t3 s5])
    show "\<And>x y z. ((prodp (prodp x y) z) |-- (prodp x (prodp y z)))"
      by (rule two)
  qed
qed

end

end

end

end
