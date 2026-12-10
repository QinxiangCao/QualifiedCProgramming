theory PropositionalProofTheoryPatterns
  imports
    "../../lib/List_Func_ext"
    "../../MinimumLogic/ProofTheory/ProofTheoryPatterns"
    "./PropositionalRewriteClass"
begin

unbundle proper_relation_syntax


text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/ProofTheoryPatterns.v
  Rocq SHA-256: B7E94B331E717883900E2C346B34C1E4048862A1A660CEDE5C7BBCE0899D18AC
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/ProofTheoryPatterns.lean
  Lean SHA-256: A32B44B9D48362EC4C980F4F1232EEA6A3FE68DD85043E56B8FA2E01811EBBB9

  The source basename collides with MinimumLogic/ProofTheory/ProofTheoryPatterns
  in this theory's own context.  The Isabelle basename alone is qualified.
  The P module is represented by this theory namespace; theorem names remain
  the Rocq names and are not registered as global simp rules.
\<close>

locale P
begin

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


context
  fixes iffp
  assumes IA: "IffAxiomatization impp iffp provable"
begin
notation iffp (infix "<-->" 50)



lemma prodp_comm:
  assumes C: "Commutativity impp provable prodp"
  shows "\<turnstile>\<^sub>p ((prodp x y) <--> (prodp y x))"
proof -
  interpret C: Commutativity impp provable prodp by fact
  have xy: "\<turnstile>\<^sub>p ((prodp x y) \<longrightarrow>\<^sub>p (prodp y x))"
    by (rule C.prodp_comm_impp[where x=x and y=y])
  have yx: "\<turnstile>\<^sub>p ((prodp y x) \<longrightarrow>\<^sub>p (prodp x y))"
    by (rule C.prodp_comm_impp[where x=y and y=x])
  show ?thesis
    by (rule provables_iffp_intros[where impp=impp and provable=provable
          and iffp=iffp and x="prodp x y" and y="prodp y x", OF AX IA xy yx])
qed

lemma left_unit:
  assumes U: "LeftUnit impp provable e prodp"
  shows "\<turnstile>\<^sub>p ((prodp e x) <--> x)"
proof -
  interpret U: LeftUnit impp provable e prodp by fact
  have xy: "\<turnstile>\<^sub>p ((prodp e x) \<longrightarrow>\<^sub>p x)" by (rule U.left_unit1)
  have yx: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (prodp e x))" by (rule U.left_unit2)
  show ?thesis
    by (rule provables_iffp_intros[where impp=impp and provable=provable
          and iffp=iffp and x="prodp e x" and y=x, OF AX IA xy yx])
qed

lemma right_unit:
  assumes U: "RightUnit impp provable e prodp"
  shows "\<turnstile>\<^sub>p ((prodp x e) <--> x)"
proof -
  interpret U: RightUnit impp provable e prodp by fact
  have xy: "\<turnstile>\<^sub>p ((prodp x e) \<longrightarrow>\<^sub>p x)" by (rule U.right_unit1)
  have yx: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (prodp x e))" by (rule U.right_unit2)
  show ?thesis
    by (rule provables_iffp_intros[where impp=impp and provable=provable
          and iffp=iffp and x="prodp x e" and y=x, OF AX IA xy yx])
qed

lemma prodp_sump_distr_l:
  assumes D: "LeftDistr impp provable prodp sump"
  shows "\<turnstile>\<^sub>p ((prodp x (sump y z)) <--> (sump (prodp x y) (prodp x z)))"
proof -
  interpret D: LeftDistr impp provable prodp sump by fact
  let ?l = "prodp x (sump y z)"
  let ?r = "sump (prodp x y) (prodp x z)"
  have lr: "\<turnstile>\<^sub>p (?l \<longrightarrow>\<^sub>p ?r)" by (rule D.left_distr1)
  have rl: "\<turnstile>\<^sub>p (?r \<longrightarrow>\<^sub>p ?l)" by (rule D.left_distr2)
  show ?thesis
    by (rule provables_iffp_intros[where impp=impp and provable=provable
          and iffp=iffp and x="?l" and y="?r", OF AX IA lr rl])
qed

lemma prodp_sump_distr_r:
  assumes D: "RightDistr impp provable prodp sump"
  shows "\<turnstile>\<^sub>p ((prodp (sump y z) x) <--> (sump (prodp y x) (prodp z x)))"
proof -
  interpret D: RightDistr impp provable prodp sump by fact
  let ?l = "prodp (sump y z) x"
  let ?r = "sump (prodp y x) (prodp z x)"
  have lr: "\<turnstile>\<^sub>p (?l \<longrightarrow>\<^sub>p ?r)" by (rule D.right_distr1)
  have rl: "\<turnstile>\<^sub>p (?r \<longrightarrow>\<^sub>p ?l)" by (rule D.right_distr2)
  show ?thesis
    by (rule provables_iffp_intros[where impp=impp and provable=provable
          and iffp=iffp and x="?l" and y="?r", OF AX IA lr rl])
qed

end

context
  fixes orp prodp funcp
  assumes O: "OrAxiomatization impp orp provable"
    and Adj: "ProofTheoryPatternsP.Adjointness impp provable prodp funcp"
begin
notation orp (infixl "||" 60)

interpretation O: OrAxiomatization impp orp provable by fact
interpretation Adj: ProofTheoryPatternsP.Adjointness impp provable prodp funcp by fact

lemma Adjoint2RDistr:
  shows "ProofTheoryPatternsP.RightDistr impp provable prodp orp"
proof -
  show ?thesis
  proof
    fix x y z
    have y_case: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (funcp x ((prodp y x) || (prodp z x))))"
      using Adj.adjoint[of y x "(prodp y x) || (prodp z x)"]
        O.provable_orp_intros1 by blast
    have z_case: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p (funcp x ((prodp y x) || (prodp z x))))"
      using Adj.adjoint[of z x "(prodp y x) || (prodp z x)"]
        O.provable_orp_intros2 by blast
    have cases: "\<turnstile>\<^sub>p ((y || z) \<longrightarrow>\<^sub>p (funcp x ((prodp y x) || (prodp z x))))"
      by (rule provables_orp_impp_fold[OF AX O y_case z_case])
    show "\<turnstile>\<^sub>p ((prodp (y || z) x) \<longrightarrow>\<^sub>p ((prodp y x) || (prodp z x)))"
      using Adj.adjoint[of "y || z" x "(prodp y x) || (prodp z x)"] cases by blast
    have left: "\<turnstile>\<^sub>p ((prodp y x) \<longrightarrow>\<^sub>p (prodp (y || z) x))"
      by (rule prodp_mono1[OF AX Adj O.provable_orp_intros1])
    have right: "\<turnstile>\<^sub>p ((prodp z x) \<longrightarrow>\<^sub>p (prodp (y || z) x))"
      by (rule prodp_mono1[OF AX Adj O.provable_orp_intros2])
    show "\<turnstile>\<^sub>p (((prodp y x) || (prodp z x)) \<longrightarrow>\<^sub>p (prodp (y || z) x))"
      by (rule provables_orp_impp_fold[OF AX O left right])
  qed
qed

lemma Adjoint2LDistr:
  assumes C: "ProofTheoryPatternsP.Commutativity impp provable prodp"
  shows "ProofTheoryPatternsP.LeftDistr impp provable prodp orp"
proof -
  have OM: "ProofTheoryPatternsP.Monotonicity impp provable orp"
    by (rule orp_Mono[OF AX O])
  have RD: "ProofTheoryPatternsP.RightDistr impp provable prodp orp"
    by (rule Adjoint2RDistr)
  show ?thesis by (rule RightDistr2LeftDistr[OF AX C OM RD])
qed

lemma prodp_orp_distr_l:
  fixes iffp (infix "<-->" 50)
  assumes IA: "IffAxiomatization impp iffp provable"

  shows "\<turnstile>\<^sub>p (prodp (x || y) z <--> ((prodp x z) || (prodp y z)))"
  by (rule prodp_sump_distr_r[OF IA Adjoint2RDistr])

end


end

fun isabelle_fold_right_prodp_no_unit ::
  "('e \<Rightarrow> 'e \<Rightarrow> 'e) \<Rightarrow> 'e \<Rightarrow> 'e list \<Rightarrow> 'e" where
  "isabelle_fold_right_prodp_no_unit prodp e [] = e"
| "isabelle_fold_right_prodp_no_unit prodp e [x] = x"
| "isabelle_fold_right_prodp_no_unit prodp e (x # y # xs) =
    prodp x (isabelle_fold_right_prodp_no_unit prodp e (y # xs))"

context
  fixes iffp impp provable
  assumes AX: "MinimumAxiomatization impp provable"
    and IA: "IffAxiomatization impp iffp provable"
begin
notation iffp (infix "<-->" 50)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact
interpretation I: IffAxiomatization impp iffp provable by fact

context
  fixes orp prodp funcp
  assumes O: "OrAxiomatization impp orp provable"
    and Adj: "ProofTheoryPatternsP.Adjointness impp provable prodp funcp"
    and C: "ProofTheoryPatternsP.Commutativity impp provable prodp"
begin
notation orp (infixl "||" 60)

interpretation Adj: ProofTheoryPatternsP.Adjointness impp provable prodp funcp by fact

lemma prodp_orp_distr_r:
  shows "\<turnstile>\<^sub>p ((prodp x (y || z)) <--> ((prodp x y) || (prodp x z)))"
  by (rule prodp_sump_distr_l[OF AX IA Adjoint2LDistr[OF AX O Adj C]])

lemma orp_funcp:
  fixes andp (infixl "&&" 65)
  assumes A: "AndAxiomatization impp andp provable"

  shows "\<turnstile>\<^sub>p ((funcp (x || y) z) <--> (funcp x z && funcp y z))"
proof -
  interpret A: AndAxiomatization impp andp provable by fact
  have M: "ProofTheoryPatternsP.Monotonicity impp provable prodp"
    by (rule ProofTheoryPatternsP.Adjoint2Mono[OF AX Adj C])
  have refl: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p z)" by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have to_x: "\<turnstile>\<^sub>p ((funcp (x || y) z) \<longrightarrow>\<^sub>p (funcp x z))"
    by (rule ProofTheoryPatternsP.funcp_mono[OF AX Adj M
          OrAxiomatization.provable_orp_intros1[OF O] refl])
  have to_y: "\<turnstile>\<^sub>p ((funcp (x || y) z) \<longrightarrow>\<^sub>p (funcp y z))"
    by (rule ProofTheoryPatternsP.funcp_mono[OF AX Adj M
          OrAxiomatization.provable_orp_intros2[OF O] refl])
  have forward: "\<turnstile>\<^sub>p ((funcp (x || y) z) \<longrightarrow>\<^sub>p (funcp x z && funcp y z))"
    by (rule provables_impp_andp_fold[OF AX A to_x to_y])
  let ?a = "funcp x z && funcp y z"
  have dx: "\<turnstile>\<^sub>p ((prodp ?a x) \<longrightarrow>\<^sub>p z)"
    using Adj.adjoint[of ?a x z] A.provable_andp_elim1 by blast
  have dy: "\<turnstile>\<^sub>p ((prodp ?a y) \<longrightarrow>\<^sub>p z)"
    using Adj.adjoint[of ?a y z] A.provable_andp_elim2 by blast
  have cases: "\<turnstile>\<^sub>p (((prodp ?a x) || (prodp ?a y)) \<longrightarrow>\<^sub>p z)"
    by (rule provables_orp_impp_fold[OF AX O dx dy])
  have distr_eq: "\<turnstile>\<^sub>p ((prodp ?a (x || y)) <--> ((prodp ?a x) || (prodp ?a y)))"
    by (rule prodp_orp_distr_r)
  have distr: "\<turnstile>\<^sub>p ((prodp ?a (x || y)) \<longrightarrow>\<^sub>p ((prodp ?a x) || (prodp ?a y)))"
    by (rule provables_iffp_elim1[
          where x="prodp ?a (x || y)" and y="(prodp ?a x) || (prodp ?a y)",
          OF AX IA distr_eq])
  have product_to_z: "\<turnstile>\<^sub>p ((prodp ?a (x || y)) \<longrightarrow>\<^sub>p z)"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX distr cases])
  have backward: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (funcp (x || y) z))"
    using Adj.adjoint[of ?a "x || y" z] product_to_z by blast
  have intro: "\<turnstile>\<^sub>p (((funcp (x || y) z) \<longrightarrow>\<^sub>p ?a) \<longrightarrow>\<^sub>p ((?a \<longrightarrow>\<^sub>p (funcp (x || y) z)) \<longrightarrow>\<^sub>p ((funcp (x || y) z) <--> ?a)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p (funcp (x || y) z)) \<longrightarrow>\<^sub>p ((funcp (x || y) z) <--> ?a))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

end

lemma funcp_andp_distr_r:
  fixes andp (infixl "&&" 65)
  assumes A: "AndAxiomatization impp andp provable"
    and Adj: "ProofTheoryPatternsP.Adjointness impp provable prodp funcp"
  shows "\<turnstile>\<^sub>p ((funcp x (y && z)) <--> (funcp x y && funcp x z))"
proof -
  interpret A: AndAxiomatization impp andp provable by fact
  interpret Adj: ProofTheoryPatternsP.Adjointness impp provable prodp funcp by fact
  have fy: "\<turnstile>\<^sub>p ((funcp x (y && z)) \<longrightarrow>\<^sub>p (funcp x y))"
    by (rule ProofTheoryPatternsP.funcp_mono2[OF AX Adj A.provable_andp_elim1])
  have fz: "\<turnstile>\<^sub>p ((funcp x (y && z)) \<longrightarrow>\<^sub>p (funcp x z))"
    by (rule ProofTheoryPatternsP.funcp_mono2[OF AX Adj A.provable_andp_elim2])
  have forward: "\<turnstile>\<^sub>p ((funcp x (y && z)) \<longrightarrow>\<^sub>p (funcp x y && funcp x z))"
    by (rule provables_impp_andp_fold[OF AX A fy fz])
  let ?a = "funcp x y && funcp x z"
  have py: "\<turnstile>\<^sub>p ((prodp ?a x) \<longrightarrow>\<^sub>p y)"
    using Adj.adjoint[of ?a x y] A.provable_andp_elim1 by blast
  have pz: "\<turnstile>\<^sub>p ((prodp ?a x) \<longrightarrow>\<^sub>p z)"
    using Adj.adjoint[of ?a x z] A.provable_andp_elim2 by blast
  have pair: "\<turnstile>\<^sub>p ((prodp ?a x) \<longrightarrow>\<^sub>p (y && z))"
    by (rule provables_impp_andp_fold[OF AX A py pz])
  have backward: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (funcp x (y && z)))"
    using Adj.adjoint[of ?a x "y && z"] pair by blast
  have intro: "\<turnstile>\<^sub>p (((funcp x (y && z)) \<longrightarrow>\<^sub>p ?a) \<longrightarrow>\<^sub>p ((?a \<longrightarrow>\<^sub>p (funcp x (y && z))) \<longrightarrow>\<^sub>p ((funcp x (y && z)) <--> ?a)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p (funcp x (y && z))) \<longrightarrow>\<^sub>p ((funcp x (y && z)) <--> ?a))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

context
  fixes falsep prodp funcp
  assumes F: "FalseAxiomatization impp falsep provable"
    and Adj: "ProofTheoryPatternsP.Adjointness impp provable prodp funcp"
begin
notation falsep ("FF")

interpretation F: FalseAxiomatization impp falsep provable by fact
interpretation Adj: ProofTheoryPatternsP.Adjointness impp provable prodp funcp by fact

lemma falsep_prodp:
  shows "\<turnstile>\<^sub>p ((prodp falsep x) <--> (FF))"
proof -
  have forward: "\<turnstile>\<^sub>p ((prodp falsep x) \<longrightarrow>\<^sub>p falsep)"
    using Adj.adjoint[of falsep x falsep] F.provable_falsep_elim by blast
  have backward: "\<turnstile>\<^sub>p ((FF) \<longrightarrow>\<^sub>p (prodp falsep x))"
    by (rule F.provable_falsep_elim)
  show ?thesis
    by (rule provables_iffp_intros[where x="prodp falsep x" and y=falsep,
          OF AX IA forward backward])
qed

lemma prodp_falsep:
  assumes C: "ProofTheoryPatternsP.Commutativity impp provable prodp"
  shows "\<turnstile>\<^sub>p ((prodp x falsep) <--> (FF))"
proof -
  interpret C: ProofTheoryPatternsP.Commutativity impp provable prodp by fact
  have swap: "\<turnstile>\<^sub>p ((prodp x falsep) \<longrightarrow>\<^sub>p (prodp falsep x))"
    by (rule C.prodp_comm_impp)
  have collapse: "\<turnstile>\<^sub>p ((prodp falsep x) \<longrightarrow>\<^sub>p falsep)"
    by (rule provables_iffp_elim1[OF AX IA falsep_prodp])
  have forward: "\<turnstile>\<^sub>p ((prodp x falsep) \<longrightarrow>\<^sub>p falsep)"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX swap collapse])
  have backward: "\<turnstile>\<^sub>p ((FF) \<longrightarrow>\<^sub>p (prodp x falsep))"
    by (rule F.provable_falsep_elim)
  show ?thesis
    by (rule provables_iffp_intros[where x="prodp x falsep" and y=falsep,
          OF AX IA forward backward])
qed

end

context
  fixes prodp
  assumes M: "ProofTheoryPatternsP.Monotonicity impp provable prodp"
begin
interpretation M: ProofTheoryPatternsP.Monotonicity impp provable prodp by fact

lemma prodp_iffp:
  assumes xx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and yy: "\<turnstile>\<^sub>p (y1 <--> y2)"
  shows "\<turnstile>\<^sub>p ((prodp x1 y1) <--> (prodp x2 y2))"
proof -
  have x12: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" by (rule provables_iffp_elim1[OF AX IA xx])
  have x21: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)" by (rule provables_iffp_elim2[OF AX IA xx])
  have y12: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)" by (rule provables_iffp_elim1[OF AX IA yy])
  have y21: "\<turnstile>\<^sub>p (y2 \<longrightarrow>\<^sub>p y1)" by (rule provables_iffp_elim2[OF AX IA yy])
  have forward: "\<turnstile>\<^sub>p ((prodp x1 y1) \<longrightarrow>\<^sub>p (prodp x2 y2))"
    by (rule M.prodp_mono[OF x12 y12])
  have backward: "\<turnstile>\<^sub>p ((prodp x2 y2) \<longrightarrow>\<^sub>p (prodp x1 y1))"
    by (rule M.prodp_mono[OF x21 y21])
  show ?thesis
    by (rule provables_iffp_intros[where x="prodp x1 y1" and y="prodp x2 y2",
          OF AX IA forward backward])
qed

lemma fold_left_iffp:
  assumes lists: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) xs1 xs2"
    and acc: "\<turnstile>\<^sub>p (x1 <--> x2)"
  shows "\<turnstile>\<^sub>p ((foldl prodp x1 xs1) <--> (foldl prodp x2 xs2))"
proof -
  have fwd_lists: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) xs1 xs2"
    using lists
    by induction (auto intro: provables_iffp_elim1[OF AX IA])
  have back_lists: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) xs2 xs1"
    using lists
    by induction (auto intro: provables_iffp_elim2[OF AX IA])
  have x12: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" by (rule provables_iffp_elim1[OF AX IA acc])
  have x21: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)" by (rule provables_iffp_elim2[OF AX IA acc])
  have forward: "\<turnstile>\<^sub>p ((foldl prodp x1 xs1) \<longrightarrow>\<^sub>p (foldl prodp x2 xs2))"
    by (rule fold_left_mono[OF M fwd_lists x12])
  have backward: "\<turnstile>\<^sub>p ((foldl prodp x2 xs2) \<longrightarrow>\<^sub>p (foldl prodp x1 xs1))"
    by (rule fold_left_mono[OF M back_lists x21])
  show ?thesis
    by (rule provables_iffp_intros[where x="foldl prodp x1 xs1"
          and y="foldl prodp x2 xs2", OF AX IA forward backward])
qed

lemma fold_left_prodp_unfold:
  assumes LU: "ProofTheoryPatternsP.LeftUnit impp provable e prodp"
  shows "\<turnstile>\<^sub>p ((foldl prodp e xs) <--> (case xs of [] \<Rightarrow> e | x # ys \<Rightarrow> foldl prodp x ys))"
proof (cases xs)
  case Nil
  then show ?thesis by (simp add: provable_iffp_refl[OF AX IA])
next
  case (Cons x ys)
  have refls: "list_all2 (\<lambda>a b. (\<turnstile>\<^sub>p (a <--> b))) ys ys"
    by (induction ys) (auto intro: provable_iffp_refl[OF AX IA])
  have first: "\<turnstile>\<^sub>p ((prodp e x) <--> x)"
    by (rule left_unit[OF AX IA LU])
  have step: "\<turnstile>\<^sub>p ((foldl prodp (prodp e x) ys) <--> (foldl prodp x ys))"
    by (rule fold_left_iffp[OF refls first])
  with Cons show ?thesis by simp
qed

lemma fold_right_prodp_unfold:
  assumes RU: "ProofTheoryPatternsP.RightUnit impp provable e prodp"
  shows "\<turnstile>\<^sub>p ((foldr prodp xs e) <--> (isabelle_fold_right_prodp_no_unit prodp e xs))"
proof (induction xs)
  case Nil
  show ?case by (simp add: provable_iffp_refl[OF AX IA])
next
  case (Cons x xs)
  have tail_IH: "\<turnstile>\<^sub>p ((foldr prodp xs e) <--> (isabelle_fold_right_prodp_no_unit prodp e xs))"
    by (rule Cons.IH)
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis by (simp add: right_unit[OF AX IA RU])
  next
    case (Cons y ys)
    have refl: "\<turnstile>\<^sub>p (x <--> x)" by (rule provable_iffp_refl[OF AX IA])
    have tail: "\<turnstile>\<^sub>p ((foldr prodp (y # ys) e) <--> (isabelle_fold_right_prodp_no_unit prodp e (y # ys)))"
      using tail_IH unfolding Cons .
    have step: "\<turnstile>\<^sub>p ((prodp x (foldr prodp (y # ys) e)) <--> (prodp x (isabelle_fold_right_prodp_no_unit prodp e (y # ys))))"
      by (rule prodp_iffp[OF refl tail])
    from step show ?thesis unfolding Cons by simp
  qed
qed

end

lemma prodp_assoc:
  assumes A: "Associativity impp provable prodp"
  shows "\<turnstile>\<^sub>p ((prodp x (prodp y z)) <--> (prodp (prodp x y) z))"
proof -
  interpret A: Associativity impp provable prodp by fact
  let ?l = "prodp x (prodp y z)"
  let ?r = "prodp (prodp x y) z"
  have lr: "\<turnstile>\<^sub>p (?l \<longrightarrow>\<^sub>p ?r)" by (rule A.prodp_assoc1)
  have rl: "\<turnstile>\<^sub>p (?r \<longrightarrow>\<^sub>p ?l)" by (rule A.prodp_assoc2)
  show ?thesis
    by (rule provables_iffp_intros[where impp=impp and provable=provable
          and iffp=iffp and x="?l" and y="?r", OF AX IA lr rl])
qed

context
  fixes prodp e
  assumes M: "Monotonicity impp provable prodp"
    and A: "Associativity impp provable prodp"
    and LU: "LeftUnit impp provable e prodp"
    and RU: "RightUnit impp provable e prodp"
begin


lemma assoc_fold_left_fold_right_equiv:
  shows "\<turnstile>\<^sub>p ((foldl prodp e xs) <--> (foldr prodp xs e))"
  by (rule provables_iffp_intros[OF AX IA
        assoc_fold_left_fold_right[OF AX M A LU RU]
        assoc_fold_right_fold_left[OF AX M A LU RU]])

lemma assoc_prodp_fold_left_equiv:
  shows "\<turnstile>\<^sub>p ((prodp (foldl prodp e xs1) (foldl prodp e xs2)) <--> (foldl prodp e (xs1 @ xs2)))"
  by (rule provables_iffp_intros[OF AX IA
        assoc_prodp_fold_left[OF AX M A LU RU]
        assoc_fold_left_app[OF AX M A LU RU]])

end

lemma isabelle_provable_iffp_sym:
  assumes xy: "\<turnstile>\<^sub>p (x <--> y)"
  shows "\<turnstile>\<^sub>p (y <--> x)"
proof -
  have yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)" by (rule provables_iffp_elim2[OF AX IA xy])
  have xy1: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" by (rule provables_iffp_elim1[OF AX IA xy])
  show ?thesis by (rule provables_iffp_intros[OF AX IA yx xy1])
qed

lemma isabelle_provable_iffp_trans:
  assumes xy: "\<turnstile>\<^sub>p (x <--> y)"
    and yz: "\<turnstile>\<^sub>p (y <--> z)"
  shows "\<turnstile>\<^sub>p (x <--> z)"
proof -
  have xy1: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" by (rule provables_iffp_elim1[OF AX IA xy])
  have yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)" by (rule provables_iffp_elim2[OF AX IA xy])
  have yz1: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)" by (rule provables_iffp_elim1[OF AX IA yz])
  have zy: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p y)" by (rule provables_iffp_elim2[OF AX IA yz])
  have xz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)" by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX xy1 yz1])
  have zx: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX zy yx])
  show ?thesis by (rule provables_iffp_intros[OF AX IA xz zx])
qed

lemma assoc_fold_left_Permutation:
  assumes M: "ProofTheoryPatternsP.Monotonicity impp provable prodp"
    and C: "ProofTheoryPatternsP.Commutativity impp provable prodp"
    and A: "ProofTheoryPatternsP.Associativity impp provable prodp"
    and perm: "Permutation ys1 ys2"
  shows "\<turnstile>\<^sub>p ((foldl prodp x ys1) <--> (foldl prodp x ys2))"
proof -
  let ?R = "\<lambda>a b. (\<turnstile>\<^sub>p (a <--> b))"
  have Eq: "Equivalence ?R"
    unfolding Equivalence_def Reflexive_def Symmetric_def Transitive_def
  proof (intro conjI allI impI)
    show "\<And>a. (\<turnstile>\<^sub>p (a <--> a))" by (rule provable_iffp_refl[OF AX IA])
    show "\<And>a b. (\<turnstile>\<^sub>p (a <--> b)) \<Longrightarrow> (\<turnstile>\<^sub>p (b <--> a))"
      by (rule isabelle_provable_iffp_sym)
    show "\<And>a b c. (\<turnstile>\<^sub>p (a <--> b)) \<Longrightarrow> (\<turnstile>\<^sub>p (b <--> c)) \<Longrightarrow>
      (\<turnstile>\<^sub>p (a <--> c))"
      by (rule isabelle_provable_iffp_trans)
  qed
  have proper: "\<And>x1 x2 y. ?R x1 x2 \<Longrightarrow> ?R (prodp x1 y) (prodp x2 y)"
  proof -
    fix x1 x2 y
    assume xx: "?R x1 x2"
    have yy: "?R y y" by (rule provable_iffp_refl[OF AX IA])
    show "?R (prodp x1 y) (prodp x2 y)" by (rule prodp_iffp[OF M xx yy])
  qed
  have swap: "\<And>x1 x2 y z. ?R x1 x2 \<Longrightarrow>
      ?R (prodp (prodp x1 y) z) (prodp (prodp x2 z) y)"
  proof -
    fix x1 x2 y z
    assume xx: "?R x1 x2"
    have assoc1: "?R (prodp (prodp x1 y) z) (prodp x1 (prodp y z))"
    proof -
      have h: "?R (prodp x1 (prodp y z)) (prodp (prodp x1 y) z)"
        by (rule prodp_assoc[OF A])
      show ?thesis by (rule isabelle_provable_iffp_sym[OF h])
    qed
    have comm: "?R (prodp y z) (prodp z y)" by (rule prodp_comm[OF AX IA C])
    have mid: "?R (prodp x1 (prodp y z)) (prodp x2 (prodp z y))"
      by (rule prodp_iffp[OF M xx comm])
    have assoc2: "?R (prodp x2 (prodp z y)) (prodp (prodp x2 z) y)"
      by (rule prodp_assoc[OF A])
    have one: "?R (prodp (prodp x1 y) z) (prodp x2 (prodp z y))"
      by (rule isabelle_provable_iffp_trans[OF assoc1 mid])
    show "?R (prodp (prodp x1 y) z) (prodp (prodp x2 z) y)"
      by (rule isabelle_provable_iffp_trans[OF one assoc2])
  qed
  have refl: "?R x x" by (rule provable_iffp_refl[OF AX IA])
  have proper_contract: "Proper (?R \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r ?R)) prodp"
    using proper unfolding Proper_def respectful_def by blast
  note fold_contract = proper_permutation_fold_left[OF Eq proper_contract swap]
  show ?thesis
    using fold_contract perm refl unfolding Proper_def respectful_def by blast
qed

lemma Build_LeftUnit':
  assumes one: "\<And>x. (\<turnstile>\<^sub>p ((prodp e x) <--> x))"
  shows "LeftUnit impp provable e prodp"
proof
  fix x
  show "\<turnstile>\<^sub>p ((prodp e x) \<longrightarrow>\<^sub>p x)"
    by (rule provables_iffp_elim1[where impp=impp and provable=provable
          and iffp=iffp and x="prodp e x" and y=x, OF AX IA one])
  show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (prodp e x))"
    by (rule provables_iffp_elim2[where impp=impp and provable=provable
          and iffp=iffp and x="prodp e x" and y=x, OF AX IA one])
qed

lemma Build_RightUnit':
  assumes one: "\<And>x. (\<turnstile>\<^sub>p ((prodp x e) <--> x))"
  shows "ProofTheoryPatternsP.RightUnit impp provable e prodp"
proof
  fix x
  show "\<turnstile>\<^sub>p ((prodp x e) \<longrightarrow>\<^sub>p x)"
    by (rule provables_iffp_elim1[where x="prodp x e" and y=x, OF AX IA one])
  show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (prodp x e))"
    by (rule provables_iffp_elim2[where x="prodp x e" and y=x, OF AX IA one])
qed

lemma Build_Associativity':
  assumes one: "\<And>x y z. (\<turnstile>\<^sub>p ((prodp (prodp x y) z) <--> (prodp x (prodp y z))))"
  shows "ProofTheoryPatternsP.Associativity impp provable prodp"
proof
  fix x y z
  show "\<turnstile>\<^sub>p ((prodp x (prodp y z)) \<longrightarrow>\<^sub>p (prodp (prodp x y) z))"
    by (rule provables_iffp_elim2[where x="prodp (prodp x y) z"
          and y="prodp x (prodp y z)", OF AX IA one])
  show "\<turnstile>\<^sub>p ((prodp (prodp x y) z) \<longrightarrow>\<^sub>p (prodp x (prodp y z)))"
    by (rule provables_iffp_elim1[where x="prodp (prodp x y) z"
          and y="prodp x (prodp y z)", OF AX IA one])
qed

end

end

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


context
  fixes iffp falsep andp
  assumes IA: "IffAxiomatization impp iffp provable"
    and F: "FalseAxiomatization impp falsep provable"
    and A: "AndAxiomatization impp andp provable"
begin
notation falsep ("FF")

notation andp (infixl "&&" 65)
notation iffp (infix "<-->" 50)



lemma falsep_andp:
  shows "\<turnstile>\<^sub>p (((FF) && x) <--> (FF))"
  by (rule P.falsep_prodp[OF AX IA F impp_andp_Adjoint[OF AX A]])

lemma andp_falsep:
  shows "\<turnstile>\<^sub>p ((x && (FF)) <--> (FF))"
  by (rule P.prodp_falsep[OF AX IA F impp_andp_Adjoint[OF AX A]
        andp_Comm[OF AX A]])

end

context
  fixes iffp orp andp
  assumes IA: "IffAxiomatization impp iffp provable"
    and O: "OrAxiomatization impp orp provable"
    and A: "AndAxiomatization impp andp provable"
begin
notation andp (infixl "&&" 65)
notation iffp (infix "<-->" 50)
notation orp (infixl "||" 60)



lemma andp_orp_distr_l:
  shows "\<turnstile>\<^sub>p (((x || y) && z) <--> ((x && z) || (y && z)))"
  by (rule P.prodp_orp_distr_l[OF AX O impp_andp_Adjoint[OF AX A] IA])

lemma andp_orp_distr_r:
  shows "\<turnstile>\<^sub>p ((x && (y || z)) <--> ((x && y) || (x && z)))"
  by (rule P.prodp_orp_distr_r[OF AX IA O impp_andp_Adjoint[OF AX A]
        andp_Comm[OF AX A]])

end

context
  fixes andp truep iffp iter_andp
  assumes AA: "AndAxiomatization impp andp provable"
    and TA: "TrueAxiomatization truep provable"
    and IA: "IffAxiomatization impp iffp provable"
    and IT: "IterAndAxiomatization_left andp iffp truep iter_andp provable"
begin
notation andp (infixl "&&" 65)
notation iffp (infix "<-->" 50)



lemma provable_iter_andp_sepc_right:
  shows "\<turnstile>\<^sub>p ((iter_andp xs) <--> (foldr andp xs truep))"
proof -
  have left: "\<turnstile>\<^sub>p ((iter_andp xs) <--> (foldl andp truep xs))"
    by (rule IterAndAxiomatization_left.provable_iter_andp_spec_left[OF IT])
  have fold: "\<turnstile>\<^sub>p ((foldl andp truep xs) <--> (foldr andp xs truep))"
    by (rule P.assoc_fold_left_fold_right_equiv[OF AX IA
          andp_Mono[OF AX AA] andp_Assoc[OF AX AA]
          andp_LU[OF AX AA TA] andp_RU[OF AX AA TA]])
  show ?thesis by (rule P.isabelle_provable_iffp_trans[OF AX IA left fold])
qed

lemma provable_iter_andp_unfold_right_assoc:
  shows "\<turnstile>\<^sub>p ((iter_andp xs) <--> (P.isabelle_fold_right_prodp_no_unit andp truep xs))"
proof -
  have spec: "\<turnstile>\<^sub>p ((iter_andp xs) <--> (foldr andp xs truep))"
    by (rule provable_iter_andp_sepc_right)
  have unfold: "\<turnstile>\<^sub>p ((foldr andp xs truep) <--> (P.isabelle_fold_right_prodp_no_unit andp truep xs))"
    by (rule P.fold_right_prodp_unfold[OF AX IA andp_Mono[OF AX AA]
          andp_RU[OF AX AA TA]])
  show ?thesis by (rule P.isabelle_provable_iffp_trans[OF AX IA spec unfold])
qed

lemma provable_iter_andp_unfold_left_assoc:
  shows "\<turnstile>\<^sub>p ((iter_andp xs) <--> (case xs of [] \<Rightarrow> truep | x # ys \<Rightarrow> foldl andp x ys))"
proof -
  have spec: "\<turnstile>\<^sub>p ((iter_andp xs) <--> (foldl andp truep xs))"
    by (rule IterAndAxiomatization_left.provable_iter_andp_spec_left[OF IT])
  have unfold: "\<turnstile>\<^sub>p ((foldl andp truep xs) <--> (case xs of [] \<Rightarrow> truep | x # ys \<Rightarrow> foldl andp x ys))"
    by (rule P.fold_left_prodp_unfold[OF AX IA andp_Mono[OF AX AA]
          andp_LU[OF AX AA TA]])
  show ?thesis by (rule P.isabelle_provable_iffp_trans[OF AX IA spec unfold])
qed

lemma iter_andp_multi_imp:
  shows "\<turnstile>\<^sub>p (((iter_andp xs) \<longrightarrow>\<^sub>p y) <--> (MinimumLanguage.multi_imp impp xs y))"
proof -
  have spec: "\<turnstile>\<^sub>p ((iter_andp xs) <--> (foldr andp xs truep))"
    by (rule provable_iter_andp_sepc_right)
  have same_y: "\<turnstile>\<^sub>p (y <--> y)" by (rule provable_iffp_refl[OF AX IA])
  have outer: "\<turnstile>\<^sub>p (((iter_andp xs) \<longrightarrow>\<^sub>p y) <--> ((foldr andp xs truep) \<longrightarrow>\<^sub>p y))"
    by (rule provables_impp_proper_iffp[proper_rule, OF AX IA spec same_y])
  have fold: "\<turnstile>\<^sub>p (((foldr andp xs truep) \<longrightarrow>\<^sub>p y) <--> (MinimumLanguage.multi_imp impp xs y))"
  proof (induction xs)
    case Nil
    show ?case unfolding MinimumLanguage.multi_imp_def
      by (simp, rule provable_truep_impp[OF AX TA IA])
  next
    case (Cons x xs)
    have curry: "\<turnstile>\<^sub>p (((x && (foldr andp xs truep)) \<longrightarrow>\<^sub>p y) <--> (x \<longrightarrow>\<^sub>p ((foldr andp xs truep) \<longrightarrow>\<^sub>p y)))"
      by (rule P.isabelle_provable_iffp_sym[OF AX IA
            provable_andp_impp[OF AX AA IA]])
    have refl_x: "\<turnstile>\<^sub>p (x <--> x)" by (rule provable_iffp_refl[OF AX IA])
    have congr: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p ((foldr andp xs truep) \<longrightarrow>\<^sub>p y)) <--> (x \<longrightarrow>\<^sub>p (MinimumLanguage.multi_imp impp xs y)))"
      by (rule provables_impp_proper_iffp[proper_rule, OF AX IA refl_x Cons.IH])
    have step: "\<turnstile>\<^sub>p (((x && (foldr andp xs truep)) \<longrightarrow>\<^sub>p y) <--> (x \<longrightarrow>\<^sub>p (MinimumLanguage.multi_imp impp xs y)))"
      by (rule P.isabelle_provable_iffp_trans[OF AX IA curry congr])
    from step show ?case unfolding MinimumLanguage.multi_imp_def by simp
  qed
  show ?thesis by (rule P.isabelle_provable_iffp_trans[OF AX IA outer fold])
qed

end


end

locale D1
begin

context
  fixes derivable1 logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
begin
notation logic_equiv (infix "--||--" 39)

interpretation ED: EquivDerivable1 derivable1 logic_equiv by fact

lemma prodp_comm:
  assumes C: "ProofTheoryPatternsD1.Commutativity derivable1 prodp"
  shows "(prodp x y) --||-- (prodp y x)"
proof -
  interpret C: ProofTheoryPatternsD1.Commutativity derivable1 prodp by fact
  show ?thesis
    unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF C.derivable1_prodp_comm C.derivable1_prodp_comm])
qed

lemma left_unit:
  assumes U: "ProofTheoryPatternsD1.LeftUnit derivable1 e prodp"
  shows "(prodp e x) --||-- x"
proof -
  interpret U: ProofTheoryPatternsD1.LeftUnit derivable1 e prodp by fact
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF U.left_unit1 U.left_unit2])
qed

lemma right_unit:
  assumes U: "ProofTheoryPatternsD1.RightUnit derivable1 e prodp"
  shows "(prodp x e) --||-- x"
proof -
  interpret U: ProofTheoryPatternsD1.RightUnit derivable1 e prodp by fact
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF U.right_unit1 U.right_unit2])
qed

lemma prodp_sump_distr_l:
  assumes D: "ProofTheoryPatternsD1.LeftDistr derivable1 prodp sump"
  shows "(prodp x (sump y z)) --||-- (sump (prodp x y) (prodp x z))"
proof -
  interpret D: ProofTheoryPatternsD1.LeftDistr derivable1 prodp sump by fact
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF D.left_distr1 D.left_distr2])
qed

lemma prodp_sump_distr_r:
  assumes D: "ProofTheoryPatternsD1.RightDistr derivable1 prodp sump"
  shows "(prodp (sump y z) x) --||-- (sump (prodp y x) (prodp z x))"
proof -
  interpret D: ProofTheoryPatternsD1.RightDistr derivable1 prodp sump by fact
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF D.right_distr1 D.right_distr2])
qed

end

context
  fixes derivable1 orp
  assumes B: "BasicDeduction derivable1"
    and O: "OrDeduction orp derivable1"
begin
notation derivable1 (infix "|--" 40)
notation orp (infixl "||" 60)

interpretation O: OrDeduction orp derivable1 by fact

context
  fixes prodp funcp
  assumes Adj: "ProofTheoryPatternsD1.Adjointness derivable1 prodp funcp"
begin
interpretation Adj: ProofTheoryPatternsD1.Adjointness derivable1 prodp funcp by fact

lemma Adjoint2RDistr:
  shows "ProofTheoryPatternsD1.RightDistr derivable1 prodp orp"
proof -
  show ?thesis
  proof
    fix x y z
    have y_case: "y |-- (funcp x ((prodp y x) || (prodp z x)))"
      using Adj.adjoint[of y x "(prodp y x) || (prodp z x)"]
        O.derivable1_orp_intros1 by blast
    have z_case: "z |-- (funcp x ((prodp y x) || (prodp z x)))"
      using Adj.adjoint[of z x "(prodp y x) || (prodp z x)"]
        O.derivable1_orp_intros2 by blast
    have cases: "(y || z) |-- (funcp x ((prodp y x) || (prodp z x)))"
      by (rule O.derivable1_orp_elim[OF y_case z_case])
    show "(prodp (y || z) x) |-- ((prodp y x) || (prodp z x))"
      using Adj.adjoint[of "y || z" x "(prodp y x) || (prodp z x)"] cases by blast
    have left: "(prodp y x) |-- (prodp (y || z) x)"
      by (rule ProofTheoryPatternsD1.prodp_mono1[OF B Adj O.derivable1_orp_intros1])
    have right: "(prodp z x) |-- (prodp (y || z) x)"
      by (rule ProofTheoryPatternsD1.prodp_mono1[OF B Adj O.derivable1_orp_intros2])
    show "((prodp y x) || (prodp z x)) |-- (prodp (y || z) x)"
      by (rule O.derivable1_orp_elim[OF left right])
  qed
qed

lemma Adjoint2LDistr:
  assumes C: "ProofTheoryPatternsD1.Commutativity derivable1 prodp"
  shows "ProofTheoryPatternsD1.LeftDistr derivable1 prodp orp"
proof -
  have OM: "ProofTheoryPatternsD1.Monotonicity derivable1 orp"
    by (rule derivable1_orp_Mono[OF B O])
  have RD: "ProofTheoryPatternsD1.RightDistr derivable1 prodp orp"
    by (rule Adjoint2RDistr)
  show ?thesis by (rule ProofTheoryPatternsD1.RightDistr2LeftDistr[OF B C OM RD])
qed

end


end

context
  fixes derivable1 logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
begin
notation derivable1 (infix "|--" 40)
notation logic_equiv (infix "--||--" 39)

interpretation ED: EquivDerivable1 derivable1 logic_equiv by fact

context
  fixes orp prodp funcp
  assumes B: "BasicDeduction derivable1"
    and O: "OrDeduction orp derivable1"
    and Adj: "ProofTheoryPatternsD1.Adjointness derivable1 prodp funcp"
begin
notation orp (infixl "||" 60)



lemma prodp_orp_distr_l:
  shows "(prodp (x || y) z) --||-- ((prodp x z) || (prodp y z))"
  by (rule prodp_sump_distr_r[OF ED Adjoint2RDistr[OF B O Adj]])

lemma prodp_orp_distr_r:
  assumes C: "ProofTheoryPatternsD1.Commutativity derivable1 prodp"
  shows "(prodp x (y || z)) --||-- ((prodp x y) || (prodp x z))"
  by (rule prodp_sump_distr_l[OF ED Adjoint2LDistr[OF B O Adj C]])

end

context
  fixes prodp funcp andp
  assumes B: "BasicDeduction derivable1"
    and Adj: "ProofTheoryPatternsD1.Adjointness derivable1 prodp funcp"
    and A: "AndDeduction andp derivable1"
begin
notation andp (infixl "&&" 65)

interpretation B: BasicDeduction derivable1 by fact
interpretation Adj: ProofTheoryPatternsD1.Adjointness derivable1 prodp funcp by fact
interpretation A: AndDeduction andp derivable1 by fact

lemma orp_funcp:
  fixes orp (infixl "||" 60)
  assumes O: "OrDeduction orp derivable1"
    and C: "ProofTheoryPatternsD1.Commutativity derivable1 prodp"
  shows "(funcp (x || y) z) --||-- ((funcp x z) && (funcp y z))"
proof -
  interpret O: OrDeduction orp derivable1 by fact
  have M: "ProofTheoryPatternsD1.Monotonicity derivable1 prodp"
    by (rule ProofTheoryPatternsD1.Adjoint2Mono[OF B Adj C])
  have left: "(funcp (x || y) z) |-- (funcp x z)"
    by (rule ProofTheoryPatternsD1.funcp_mono[OF B Adj M O.derivable1_orp_intros1 B.derivable1_refl])
  have right: "(funcp (x || y) z) |-- (funcp y z)"
    by (rule ProofTheoryPatternsD1.funcp_mono[OF B Adj M O.derivable1_orp_intros2 B.derivable1_refl])
  have forward: "(funcp (x || y) z) |-- ((funcp x z) && (funcp y z))"
    by (rule A.derivable1s_truep_intros[OF left right])
  let ?a = "(funcp x z) && (funcp y z)"
  have dx: "(prodp ?a x) |-- z"
    using Adj.adjoint A.derivable1_andp_elim1 by blast
  have dy: "(prodp ?a y) |-- z"
    using Adj.adjoint A.derivable1_andp_elim2 by blast
  have cases: "(prodp ?a x || prodp ?a y) |-- z"
    by (rule O.derivable1_orp_elim[OF dx dy])
  have dist: "(prodp ?a (x || y)) --||-- (prodp ?a x || prodp ?a y)"
    by (rule prodp_orp_distr_r[OF B O Adj C])
  have step: "(prodp ?a (x || y)) |-- (prodp ?a x || prodp ?a y)"
    using dist unfolding ED.logic_equiv_derivable1 by blast
  have backward: "?a |-- (funcp (x || y) z)"
    using B.derivable1_trans[OF step cases] Adj.adjoint by blast
  show ?thesis unfolding ED.logic_equiv_derivable1 by (rule conjI[OF forward backward])
qed

lemma funcp_andp_distr_r:
  "(funcp x (y && z)) --||-- ((funcp x y) && (funcp x z))"
proof -
  have fy: "(funcp x (y && z)) |-- (funcp x y)"
    by (rule ProofTheoryPatternsD1.funcp_mono2[OF B Adj A.derivable1_andp_elim1])
  have fz: "(funcp x (y && z)) |-- (funcp x z)"
    by (rule ProofTheoryPatternsD1.funcp_mono2[OF B Adj A.derivable1_andp_elim2])
  have forward: "(funcp x (y && z)) |-- ((funcp x y) && (funcp x z))"
    by (rule A.derivable1s_truep_intros[OF fy fz])
  let ?a = "(funcp x y) && (funcp x z)"
  have py: "(prodp ?a x) |-- y" using Adj.adjoint A.derivable1_andp_elim1 by blast
  have pz: "(prodp ?a x) |-- z" using Adj.adjoint A.derivable1_andp_elim2 by blast
  have backward: "?a |-- (funcp x (y && z))"
    using A.derivable1s_truep_intros[OF py pz] Adj.adjoint by blast
  show ?thesis unfolding ED.logic_equiv_derivable1 by (rule conjI[OF forward backward])
qed

end

context
  fixes falsep prodp funcp
  assumes F: "FalseDeduction falsep derivable1"
    and Adj: "ProofTheoryPatternsD1.Adjointness derivable1 prodp funcp"
begin
notation falsep ("FF")

interpretation F: FalseDeduction falsep derivable1 by fact
interpretation Adj: ProofTheoryPatternsD1.Adjointness derivable1 prodp funcp by fact

lemma falsep_prodp:
  shows "(prodp falsep x) --||-- (FF)"
proof -
  have forward: "(prodp falsep x) |-- (FF)"
    using Adj.adjoint[of falsep x falsep] F.derivable1_falsep_elim by blast
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF forward F.derivable1_falsep_elim])
qed

lemma prodp_falsep:
  assumes B: "BasicDeduction derivable1"
  assumes C: "ProofTheoryPatternsD1.Commutativity derivable1 prodp"
  shows "(prodp x falsep) --||-- (FF)"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret C: ProofTheoryPatternsD1.Commutativity derivable1 prodp by fact
  have base: "(prodp falsep x) --||-- (FF)"
    by (rule falsep_prodp)
  have collapse: "(prodp falsep x) |-- (FF)"
    using base unfolding ED.logic_equiv_derivable1 by blast
  have forward: "(prodp x falsep) |-- (FF)"
    by (rule B.derivable1_trans[OF C.derivable1_prodp_comm collapse])
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF forward F.derivable1_falsep_elim])
qed

end

lemma prodp_iffp:
  assumes M: "ProofTheoryPatternsD1.Monotonicity derivable1 prodp"
    and xx: "x1 --||-- x2"
    and yy: "y1 --||-- y2"
  shows "(prodp x1 y1) --||-- (prodp x2 y2)"
proof -
  interpret M: ProofTheoryPatternsD1.Monotonicity derivable1 prodp by fact
  have x12: "x1 |-- x2" and x21: "x2 |-- x1"
    using xx unfolding ED.logic_equiv_derivable1 by auto
  have y12: "y1 |-- y2" and y21: "y2 |-- y1"
    using yy unfolding ED.logic_equiv_derivable1 by auto
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF M.prodp_mono[OF x12 y12] M.prodp_mono[OF x21 y21]])
qed

context
  fixes prodp
  assumes M: "ProofTheoryPatternsD1.Monotonicity derivable1 prodp"
begin

lemma fold_left_iffp:
  assumes lists: "list_all2 logic_equiv xs1 xs2"
    and acc: "x1 --||-- x2"
  shows "(foldl prodp x1 xs1) --||-- (foldl prodp x2 xs2)"
proof -
  have forward: "list_all2 derivable1 xs1 xs2"
    using lists by induction (auto simp: ED.logic_equiv_derivable1)
  have backward: "list_all2 derivable1 xs2 xs1"
    using lists by induction (auto simp: ED.logic_equiv_derivable1)
  have xy: "x1 |-- x2" and yx: "x2 |-- x1"
    using acc unfolding ED.logic_equiv_derivable1 by auto
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF ProofTheoryPatternsD1.fold_left_mono[OF M forward xy]
      ProofTheoryPatternsD1.fold_left_mono[OF M backward yx]])
qed

context
  fixes e :: 'e
  assumes E: "BasicLogicEquiv logic_equiv"
begin
interpretation E: BasicLogicEquiv logic_equiv by fact

lemma fold_left_prodp_unfold:
  assumes LU: "ProofTheoryPatternsD1.LeftUnit derivable1 e prodp"
  shows "(foldl prodp e xs) --||-- (case xs of [] \<Rightarrow> e | x # ys \<Rightarrow> foldl prodp x ys)"
proof (cases xs)
  case Nil
  then show ?thesis by (simp add: E.logic_equiv_refl)
next
  case (Cons x ys)
  have same: "list_all2 logic_equiv ys ys"
    by (induction ys) (auto intro: E.logic_equiv_refl)
  have unit: "(prodp e x) --||-- x" by (rule left_unit[OF ED LU])
  have step: "(foldl prodp (prodp e x) ys) --||-- (foldl prodp x ys)"
    by (rule fold_left_iffp[OF same unit])
  with Cons show ?thesis by simp
qed

lemma fold_right_prodp_unfold:
  assumes RU: "ProofTheoryPatternsD1.RightUnit derivable1 e prodp"
  shows "(foldr prodp xs e) --||-- (P.isabelle_fold_right_prodp_no_unit prodp e xs)"
proof (induction xs)
  case Nil
  show ?case by (simp add: P.isabelle_fold_right_prodp_no_unit.simps E.logic_equiv_refl)
next
  case (Cons x xs)
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis by (simp add: P.isabelle_fold_right_prodp_no_unit.simps right_unit[OF ED RU])
  next
    case (Cons y ys)
    have tail: "(foldr prodp (y # ys) e) --||-- (P.isabelle_fold_right_prodp_no_unit prodp e (y # ys))"
      using \<open>logic_equiv (foldr prodp xs e) (P.isabelle_fold_right_prodp_no_unit prodp e xs)\<close> unfolding Cons .
    have step: "(prodp x (foldr prodp (y # ys) e)) --||-- (prodp x (P.isabelle_fold_right_prodp_no_unit prodp e (y # ys)))"
      by (rule prodp_iffp[OF M E.logic_equiv_refl tail])
    from step show ?thesis unfolding Cons by (simp add: P.isabelle_fold_right_prodp_no_unit.simps)
  qed
qed

end
end

lemma prodp_assoc:
  assumes A: "ProofTheoryPatternsD1.Associativity derivable1 prodp"
  shows "(prodp x (prodp y z)) --||-- (prodp (prodp x y) z)"
proof -
  interpret A: ProofTheoryPatternsD1.Associativity derivable1 prodp by fact
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF A.prodp_assoc1 A.prodp_assoc2])
qed

context
  fixes prodp
  assumes B: "BasicDeduction derivable1"
    and M: "ProofTheoryPatternsD1.Monotonicity derivable1 prodp"
    and A: "ProofTheoryPatternsD1.Associativity derivable1 prodp"
begin

context
  fixes e
  assumes LU: "ProofTheoryPatternsD1.LeftUnit derivable1 e prodp"
    and RU: "ProofTheoryPatternsD1.RightUnit derivable1 e prodp"
begin

lemma assoc_fold_left_fold_right_equiv:
  "(foldl prodp e xs) --||-- (foldr prodp xs e)"
  unfolding ED.logic_equiv_derivable1
  by (rule conjI[OF ProofTheoryPatternsD1.assoc_fold_left_fold_right[OF B M A LU RU]
    ProofTheoryPatternsD1.assoc_fold_right_fold_left[OF B M A LU RU]])

lemma assoc_prodp_fold_left_equiv:
  "(prodp (foldl prodp e xs1) (foldl prodp e xs2)) --||-- (foldl prodp e (xs1 @ xs2))"
  unfolding ED.logic_equiv_derivable1
  by (rule conjI[OF ProofTheoryPatternsD1.assoc_prodp_fold_left[OF B M A LU RU]
    ProofTheoryPatternsD1.assoc_fold_left_app[OF B M A LU RU]])

end

end

context
  fixes prodp
  assumes E: "BasicLogicEquiv logic_equiv"
    and M: "ProofTheoryPatternsD1.Monotonicity derivable1 prodp"
    and A: "ProofTheoryPatternsD1.Associativity derivable1 prodp"
begin
interpretation E: BasicLogicEquiv logic_equiv by fact

lemma assoc_fold_left_Permutation:
  assumes C: "ProofTheoryPatternsD1.Commutativity derivable1 prodp"
    and perm: "Permutation ys1 ys2"
  shows "(foldl prodp x ys1) --||-- (foldl prodp x ys2)"
proof -
  have Eq: "Equivalence logic_equiv"
    unfolding Equivalence_def Reflexive_def Symmetric_def Transitive_def
    by (blast intro: E.logic_equiv_refl E.logic_equiv_symm E.logic_equiv_trans)
  have proper: "\<And>x1 x2 y. (x1 --||-- x2) \<Longrightarrow> ((prodp x1 y) --||-- (prodp x2 y))"
    by (rule prodp_iffp[OF M _ E.logic_equiv_refl], assumption)
  have swap: "\<And>x1 x2 y z. (x1 --||-- x2) \<Longrightarrow>
      ((prodp (prodp x1 y) z) --||-- (prodp (prodp x2 z) y))"
  proof -
    fix x1 x2 y z
    assume xx: "x1 --||-- x2"
    have a1: "(prodp (prodp x1 y) z) --||-- (prodp x1 (prodp y z))"
      by (rule E.logic_equiv_symm[OF prodp_assoc[OF A]])
    have comm: "(prodp y z) --||-- (prodp z y)" by (rule prodp_comm[OF ED C])
    have mid: "(prodp x1 (prodp y z)) --||-- (prodp x2 (prodp z y))"
      by (rule prodp_iffp[OF M xx comm])
    have a2: "(prodp x2 (prodp z y)) --||-- (prodp (prodp x2 z) y)"
      by (rule prodp_assoc[OF A])
    show "(prodp (prodp x1 y) z) --||-- (prodp (prodp x2 z) y)"
      by (rule E.logic_equiv_trans[OF E.logic_equiv_trans[OF a1 mid] a2])
  qed
  have proper_contract: "Proper (logic_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r logic_equiv)) prodp"
    using proper unfolding Proper_def respectful_def by blast
  note fold_contract = proper_permutation_fold_left[OF Eq proper_contract swap]
  show ?thesis
    using fold_contract perm E.logic_equiv_refl unfolding Proper_def respectful_def by blast
qed

end

lemma Build_LeftUnit':
  assumes one: "\<And>x. ((prodp e x) --||-- x)"
  shows "ProofTheoryPatternsD1.LeftUnit derivable1 e prodp"
proof -
  show ?thesis
  proof
    fix x
    from one[of x] show "(prodp e x) |-- x"
      unfolding ED.logic_equiv_derivable1 by blast
    from one[of x] show "x |-- (prodp e x)"
      unfolding ED.logic_equiv_derivable1 by blast
  qed
qed

lemma Build_RightUnit':
  assumes one: "\<And>x. ((prodp x e) --||-- x)"
  shows "ProofTheoryPatternsD1.RightUnit derivable1 e prodp"
proof -
  show ?thesis
  proof
    fix x
    from one[of x] show "(prodp x e) |-- x"
      unfolding ED.logic_equiv_derivable1 by blast
    from one[of x] show "x |-- (prodp x e)"
      unfolding ED.logic_equiv_derivable1 by blast
  qed
qed

lemma Build_Associativity':
  assumes one: "\<And>x y z. ((prodp (prodp x y) z) --||-- (prodp x (prodp y z)))"
  shows "ProofTheoryPatternsD1.Associativity derivable1 prodp"
proof -
  show ?thesis
  proof
    fix x y z
    from one[of x y z] show "(prodp x (prodp y z)) |-- (prodp (prodp x y) z)"
      unfolding ED.logic_equiv_derivable1 by blast
    from one[of x y z] show "(prodp (prodp x y) z) |-- (prodp x (prodp y z))"
      unfolding ED.logic_equiv_derivable1 by blast
  qed
qed

end

end

unbundle no proper_relation_syntax

end
