theory TheoryOfCancel
  imports
    "./SeparationRewriteClass"
    "../../lib/PTree"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ProofTheory/TheoryOfCancel.v
  Rocq SHA-256: CDF4B3D9FB532D10EE2584FC0611FFEBAF7D0AC5153A029B2E5BF8C54A246080
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ProofTheory/TheoryOfCancel.lean
  Lean SHA-256: DA2F7337053CDC0C0570FC8347F7747A903794E2C80182FFAFCE4137737DDA3A

  The source StructOfCancel operation instances are shared by a law-free
  context. Datatypes do not inherit unused source laws; recursion order is
  unchanged.
\<close>

datatype (plugins del: "quickcheck") expr_deep =
    impp_deep expr_deep expr_deep
  | sepcon_deep expr_deep expr_deep
  | emp_deep
  | varp_deep nat

fun beq :: "expr_deep \<Rightarrow> expr_deep \<Rightarrow> bool" where
  "beq emp_deep emp_deep = True"
| "beq (varp_deep x) (varp_deep y) = (x = y)"
| "beq (sepcon_deep p11 p12) (sepcon_deep p21 p22) =
    (beq p11 p21 \<and> beq p12 p22)"
| "beq (impp_deep p11 p12) (impp_deep p21 p22) =
    (beq p11 p21 \<and> beq p12 p22)"
| "beq _ _ = False"

datatype (plugins del: "quickcheck") 'e tree_pos =
    var_pos 'e "PTree.positive option"
  | sepcon_pos "'e tree_pos" "'e tree_pos"

fun positive_succ :: "PTree.positive \<Rightarrow> PTree.positive" where
  "positive_succ PTree.xH = PTree.xO PTree.xH"
| "positive_succ (PTree.xO p) = PTree.xI p"
| "positive_succ (PTree.xI p) = PTree.xO (positive_succ p)"

fun cancel_mark_context ::
  "expr_deep \<Rightarrow> expr_deep \<Rightarrow> 'e tree_pos \<Rightarrow>
    PTree.positive \<Rightarrow> 'e tree_pos \<times> bool" where
  "cancel_mark_context (sepcon_deep dp dq) q (sepcon_pos tp tq) key =
    (case cancel_mark_context dp q tp key of
       (tp', True) \<Rightarrow> (sepcon_pos tp' tq, True)
     | (tp', False) \<Rightarrow>
         (case cancel_mark_context dq q tq key of
            (tq', True) \<Rightarrow> (sepcon_pos tp tq', True)
          | (tq', False) \<Rightarrow> (sepcon_pos tp tq, False)))"
| "cancel_mark_context p q (var_pos sp mark) key =
    (if beq p q then
       (case mark of None \<Rightarrow> (var_pos sp (Some key), True)
        | Some old \<Rightarrow> (var_pos sp mark, False))
     else (var_pos sp mark, False))"
| "cancel_mark_context p q (sepcon_pos tp tq) key =
    (sepcon_pos tp tq, False)"

fun cancel_mark' ::
  "expr_deep \<Rightarrow> expr_deep \<Rightarrow> 'e tree_pos \<Rightarrow>
    'e tree_pos \<Rightarrow> PTree.positive \<Rightarrow>
    'e tree_pos \<times> 'e tree_pos \<times> PTree.positive" where
  "cancel_mark' dep (sepcon_deep dp dq) tep (sepcon_pos tp tq) key =
    (case cancel_mark' dep dp tep tp key of
       (tep', tp', key') \<Rightarrow>
         (case cancel_mark' dep dq tep' tq key' of
            (tep'', tq', key'') \<Rightarrow> (tep'', sepcon_pos tp' tq', key'')))"
| "cancel_mark' dep q tep (var_pos sq mark) key =
    (case cancel_mark_context dep q tep key of
       (tep', True) \<Rightarrow> (tep', var_pos sq (Some key), positive_succ key)
     | (tep', False) \<Rightarrow> (tep', var_pos sq None, key))"
| "cancel_mark' dep deq tep teq key = (tep, teq, key)"

definition cancel_mark ::
  "expr_deep \<Rightarrow> expr_deep \<Rightarrow> 'e tree_pos \<Rightarrow>
    'e tree_pos \<Rightarrow> 'e tree_pos \<times> 'e tree_pos" where
  "cancel_mark dep deq tep teq =
    (case cancel_mark' dep deq tep teq PTree.xH of
       (tep', teq', key') \<Rightarrow> (tep', teq'))"

locale Cancel_Operations = MinimumLanguage impp + SepconLanguage sepcon + EmpLanguage emp
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e
begin

fun unmark_sort' where
  "unmark_sort' (sepcon_pos tp tq) =
    (case unmark_sort' tp of
       None \<Rightarrow> unmark_sort' tq
     | Some sp \<Rightarrow>
         (case unmark_sort' tq of None \<Rightarrow> Some sp
          | Some sq \<Rightarrow> Some (sp \<star>\<^sub>p sq)))"
| "unmark_sort' (var_pos sq None) = Some sq"
| "unmark_sort' (var_pos sq (Some key)) = None"

definition unmark_sort where
  "unmark_sort tep =
    (case unmark_sort' tep of Some sp \<Rightarrow> sp | None \<Rightarrow> emp)"

definition cancel_different where
  "cancel_different tep teq =(unmark_sort tep) \<longrightarrow>\<^sub>p (unmark_sort teq)"

fun mark_sort' where
  "mark_sort' (sepcon_pos tp tq) m =
    mark_sort' tq (mark_sort' tp m)"
| "mark_sort' (var_pos sq None) m = m"
| "mark_sort' (var_pos sq (Some pos)) m =
    (case PTree.get_rec pos m of
       None \<Rightarrow> PTree.set_rec pos sq m
     | Some sp \<Rightarrow> PTree.set_rec pos (sp \<star>\<^sub>p sq) m)"

definition mark_sort where
  "mark_sort tep = mark_sort' tep PTree.empty"

definition cancel_same where
  "cancel_same tep teq = (mark_sort tep = mark_sort teq)"

fun restore' where
  "restore' (sepcon_pos tp tq) =(restore' tp) \<star>\<^sub>p (restore' tq)"
| "restore' (var_pos sp mark) = sp"

definition restore where
  "restore tep teq =(restore' tep) \<longrightarrow>\<^sub>p (restore' teq)"

end

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e
    and provable :: "'e \<Rightarrow> bool"
  assumes Min: "MinimumAxiomatization impp provable"
    and S: "SepconAxiomatization impp sepcon provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)


interpretation C: Cancel_Operations impp sepcon emp .

interpretation S: SepconAxiomatization impp sepcon provable by fact

lemma provable_sepcon_assoc2:
  shows "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z)))"
  by (rule SeparationLogic.provable_sepcon_assoc2[OF Min S])

lemma switch:
  shows "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p (p \<star>\<^sub>p q)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p p) \<star>\<^sub>p (y \<star>\<^sub>p q)))"
proof -
  have a1: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p (p \<star>\<^sub>p q)) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p (p \<star>\<^sub>p q))))"
    by (rule SeparationLogic.provable_sepcon_assoc2[OF Min S])
  have q_p: "\<turnstile>\<^sub>p ((p \<star>\<^sub>p q) \<longrightarrow>\<^sub>p (q \<star>\<^sub>p p))"
    by (rule S.provable_sepcon_comm_impp)
  have a2: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p (p \<star>\<^sub>p q))) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p (q \<star>\<^sub>p p))))"
  proof -
    have refl_x: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    have refl_y: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p y)" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    have inner: "\<turnstile>\<^sub>p ((y \<star>\<^sub>p (p \<star>\<^sub>p q)) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p (q \<star>\<^sub>p p)))"
      by (rule S.provable_sepcon_mono[OF refl_y q_p])
    show ?thesis by (rule S.provable_sepcon_mono[OF refl_x inner])
  qed
  have a3: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p (q \<star>\<^sub>p p))) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p ((y \<star>\<^sub>p q) \<star>\<^sub>p p)))"
  proof -
    have refl_x: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    show ?thesis by (rule S.provable_sepcon_mono[OF refl_x S.provable_sepcon_assoc1])
  qed
  have yp: "\<turnstile>\<^sub>p (((y \<star>\<^sub>p q) \<star>\<^sub>p p) \<longrightarrow>\<^sub>p (p \<star>\<^sub>p (y \<star>\<^sub>p q)))"
    by (rule S.provable_sepcon_comm_impp)
  have a4: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p ((y \<star>\<^sub>p q) \<star>\<^sub>p p)) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (p \<star>\<^sub>p (y \<star>\<^sub>p q))))"
    by (rule S.provable_sepcon_mono[OF MinimumAxiomatization.provable_impp_refl[OF Min] yp])
  have a5: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (p \<star>\<^sub>p (y \<star>\<^sub>p q))) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p p) \<star>\<^sub>p (y \<star>\<^sub>p q)))"
    by (rule S.provable_sepcon_assoc1)
  have h12: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p (p \<star>\<^sub>p q)) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p (q \<star>\<^sub>p p))))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min a1 a2])
  have h123: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p (p \<star>\<^sub>p q)) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p ((y \<star>\<^sub>p q) \<star>\<^sub>p p)))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min h12 a3])
  have h1234: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p (p \<star>\<^sub>p q)) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (p \<star>\<^sub>p (y \<star>\<^sub>p q))))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min h123 a4])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min h1234 a5])
qed

end

context Cancel_Operations
begin

fun build :: "'e expr list \<Rightarrow> 'e expr" where
  "build [] = emp"
| "build (p # ps) =p \<star>\<^sub>p (build ps)"

end

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e
    and provable :: "'e \<Rightarrow> bool"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)


interpretation C: Cancel_Operations impp sepcon emp .

context
  assumes Min: "MinimumAxiomatization impp provable"
    and S: "SepconAxiomatization impp sepcon provable"
begin
interpretation S: SepconAxiomatization impp sepcon provable by fact

lemma build_cons:
  shows "\<turnstile>\<^sub>p ((C.build (l1 @ e # l2)) \<longrightarrow>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p e))"
proof (induction l1)
  case Nil
  show ?case by (simp, rule S.provable_sepcon_comm_impp)
next
  case (Cons a l1)
  have step1: "\<turnstile>\<^sub>p ((a \<star>\<^sub>p (C.build (l1 @ e # l2))) \<longrightarrow>\<^sub>p (a \<star>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p e)))"
    by (rule S.provable_sepcon_mono[OF MinimumAxiomatization.provable_impp_refl[OF Min] Cons.IH])
  have step2: "\<turnstile>\<^sub>p ((a \<star>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p e)) \<longrightarrow>\<^sub>p ((a \<star>\<^sub>p (C.build (l1 @ l2))) \<star>\<^sub>p e))"
    by (rule S.provable_sepcon_assoc1)
  show ?case by (simp, rule MinimumAxiomatization.aux_minimun_rule02[OF Min step1 step2])
qed

lemma sepcon_build:
  shows "\<turnstile>\<^sub>p (((C.build (l1 @ l2)) \<star>\<^sub>p e) \<longrightarrow>\<^sub>p (C.build (l1 @ e # l2)))"
proof (induction l1)
  case Nil
  show ?case by (simp, rule S.provable_sepcon_comm_impp)
next
  case (Cons a l1)
  have step1: "\<turnstile>\<^sub>p (((a \<star>\<^sub>p (C.build (l1 @ l2))) \<star>\<^sub>p e) \<longrightarrow>\<^sub>p (a \<star>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p e)))"
    by (rule SeparationLogic.provable_sepcon_assoc2[OF Min S])
  have step2: "\<turnstile>\<^sub>p ((a \<star>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p e)) \<longrightarrow>\<^sub>p (a \<star>\<^sub>p (C.build (l1 @ e # l2))))"
    by (rule S.provable_sepcon_mono[OF MinimumAxiomatization.provable_impp_refl[OF Min] Cons.IH])
  show ?case by (simp, rule MinimumAxiomatization.aux_minimun_rule02[OF Min step1 step2])
qed

lemma add1:
  shows "\<turnstile>\<^sub>p ((C.build (PTree.elements (C.mark_sort' (var_pos e' (Some p)) m))) \<longrightarrow>\<^sub>p ((C.build (PTree.elements m)) \<star>\<^sub>p e'))"
proof (cases "PTree.get_rec p m")
  case None
  obtain l1 l2 where old: "PTree.elements m = l1 @ l2"
    and new: "PTree.elements (PTree.set_rec p e' m) = l1 @ e' # l2"
    using PTree.elements_set_none[OF None] by blast
  show ?thesis unfolding C.mark_sort'.simps None option.case old new
    by (rule build_cons)
next
  case (Some a)
  obtain l1 l2 where old: "PTree.elements m = l1 @ a # l2"
    and new: "PTree.elements (PTree.set_rec p (a \<star>\<^sub>p e') m) =
      l1 @ sepcon a e' # l2"
    using PTree.elements_set_some[OF Some] by blast
  have first: "\<turnstile>\<^sub>p ((C.build (l1 @ sepcon a e' # l2)) \<longrightarrow>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p (a \<star>\<^sub>p e')))"
    by (rule build_cons)
  have assoc: "\<turnstile>\<^sub>p (((C.build (l1 @ l2)) \<star>\<^sub>p (a \<star>\<^sub>p e')) \<longrightarrow>\<^sub>p (((C.build (l1 @ l2)) \<star>\<^sub>p a) \<star>\<^sub>p e'))"
    by (rule SepconAxiomatization.provable_sepcon_assoc1[OF S])
  have insert: "\<turnstile>\<^sub>p (((C.build (l1 @ l2)) \<star>\<^sub>p a) \<longrightarrow>\<^sub>p (C.build (l1 @ a # l2)))"
    by (rule sepcon_build)
  have refl: "\<turnstile>\<^sub>p (e' \<longrightarrow>\<^sub>p e')" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
  have mono: "\<turnstile>\<^sub>p ((((C.build (l1 @ l2)) \<star>\<^sub>p a) \<star>\<^sub>p e') \<longrightarrow>\<^sub>p ((C.build (l1 @ a # l2)) \<star>\<^sub>p e'))"
    by (rule SepconAxiomatization.provable_sepcon_mono[OF S insert refl])
  have one: "\<turnstile>\<^sub>p ((C.build (l1 @ sepcon a e' # l2)) \<longrightarrow>\<^sub>p (((C.build (l1 @ l2)) \<star>\<^sub>p a) \<star>\<^sub>p e'))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min first assoc])
  have result: "\<turnstile>\<^sub>p ((C.build (l1 @ sepcon a e' # l2)) \<longrightarrow>\<^sub>p ((C.build (l1 @ a # l2)) \<star>\<^sub>p e'))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min one mono])
  show ?thesis unfolding C.mark_sort'.simps Some option.case old new by (rule result)
qed

lemma add2:
  shows "\<turnstile>\<^sub>p (((C.build (PTree.elements m)) \<star>\<^sub>p e') \<longrightarrow>\<^sub>p (C.build (PTree.elements (C.mark_sort' (var_pos e' (Some p)) m))))"
proof (cases "PTree.get_rec p m")
  case None
  obtain l1 l2 where old: "PTree.elements m = l1 @ l2"
    and new: "PTree.elements (PTree.set_rec p e' m) = l1 @ e' # l2"
    using PTree.elements_set_none[OF None] by blast
  show ?thesis unfolding C.mark_sort'.simps None option.case old new
    by (rule sepcon_build)
next
  case (Some a)
  obtain l1 l2 where old: "PTree.elements m = l1 @ a # l2"
    and new: "PTree.elements (PTree.set_rec p (a \<star>\<^sub>p e') m) =
      l1 @ sepcon a e' # l2"
    using PTree.elements_set_some[OF Some] by blast
  have remove: "\<turnstile>\<^sub>p ((C.build (l1 @ a # l2)) \<longrightarrow>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p a))"
    by (rule build_cons)
  have refl: "\<turnstile>\<^sub>p (e' \<longrightarrow>\<^sub>p e')" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
  have mono: "\<turnstile>\<^sub>p (((C.build (l1 @ a # l2)) \<star>\<^sub>p e') \<longrightarrow>\<^sub>p (((C.build (l1 @ l2)) \<star>\<^sub>p a) \<star>\<^sub>p e'))"
    by (rule SepconAxiomatization.provable_sepcon_mono[OF S remove refl])
  have assoc: "\<turnstile>\<^sub>p ((((C.build (l1 @ l2)) \<star>\<^sub>p a) \<star>\<^sub>p e') \<longrightarrow>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p (a \<star>\<^sub>p e')))"
    by (rule SeparationLogic.provable_sepcon_assoc2[OF Min S])
  have insert: "\<turnstile>\<^sub>p (((C.build (l1 @ l2)) \<star>\<^sub>p (a \<star>\<^sub>p e')) \<longrightarrow>\<^sub>p (C.build (l1 @ sepcon a e' # l2)))"
    by (rule sepcon_build)
  have one: "\<turnstile>\<^sub>p (((C.build (l1 @ a # l2)) \<star>\<^sub>p e') \<longrightarrow>\<^sub>p ((C.build (l1 @ l2)) \<star>\<^sub>p (a \<star>\<^sub>p e')))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min mono assoc])
  have result: "\<turnstile>\<^sub>p (((C.build (l1 @ a # l2)) \<star>\<^sub>p e') \<longrightarrow>\<^sub>p (C.build (l1 @ sepcon a e' # l2)))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min one insert])
  show ?thesis unfolding C.mark_sort'.simps Some option.case old new by (rule result)
qed

end

lemma L1_before1:
  assumes E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p (sp \<longrightarrow>\<^sub>p (C.build (PTree.elements (C.mark_sort (var_pos sp (Some p))))))"
proof -
  interpret E: EmpAxiomatization impp sepcon emp provable by fact
  show ?thesis
    unfolding C.mark_sort_def C.mark_sort'.simps PTree.get_empty option.case
      PTree.elements_set_empty
    by (simp, rule E.provable_derives_sepcon_emp)
qed

context
  assumes Min: "MinimumAxiomatization impp provable"
    and S: "SepconAxiomatization impp sepcon provable"
begin

lemma L1_before2:
  assumes E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p (((C.unmark_sort p1) \<star>\<^sub>p (C.unmark_sort p2)) \<longrightarrow>\<^sub>p (C.unmark_sort (sepcon_pos p1 p2)))"
proof -
  interpret LU: ProofTheoryPatternsP.LeftUnit impp provable emp sepcon
    by (rule sepcon_LU[OF Min S E])
  interpret RU: ProofTheoryPatternsP.RightUnit impp provable emp sepcon
    by (rule sepcon_RU[OF E])
  show ?thesis unfolding C.unmark_sort_def C.unmark_sort'.simps
    by (cases "C.unmark_sort' p1"; cases "C.unmark_sort' p2";
        simp add: LU.left_unit1 RU.right_unit1 MinimumAxiomatization.provable_impp_refl[OF Min])
qed

lemma isabelle_L1_before3_aux:
  assumes h: "\<turnstile>\<^sub>p (((C.build (PTree.elements m1)) \<star>\<^sub>p (C.build (PTree.elements m2))) \<longrightarrow>\<^sub>p (C.build (PTree.elements m3)))"
  shows "\<turnstile>\<^sub>p (((C.build (PTree.elements m1)) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort' p m2)))) \<longrightarrow>\<^sub>p (C.build (PTree.elements (C.mark_sort' p m3))))"
  using h
proof (induction p arbitrary: m1 m2 m3)
  case (var_pos e mark)
  show ?case
  proof (cases mark)
    case None
    with var_pos.prems show ?thesis by simp
  next
    case (Some pos)
    let ?B = "\<lambda>m. C.build (PTree.elements m)"
    have refl1: "\<turnstile>\<^sub>p ((?B m1) \<longrightarrow>\<^sub>p (?B m1))"
      by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    have add_m2: "\<turnstile>\<^sub>p ((?B (C.mark_sort' (var_pos e (Some pos)) m2)) \<longrightarrow>\<^sub>p ((?B m2) \<star>\<^sub>p e))"
      by (rule add1[OF Min S])
    have step1: "\<turnstile>\<^sub>p (((?B m1) \<star>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m2))) \<longrightarrow>\<^sub>p ((?B m1) \<star>\<^sub>p ((?B m2) \<star>\<^sub>p e)))"
      by (rule SepconAxiomatization.provable_sepcon_mono[OF S refl1 add_m2])
    have step2: "\<turnstile>\<^sub>p (((?B m1) \<star>\<^sub>p ((?B m2) \<star>\<^sub>p e)) \<longrightarrow>\<^sub>p (((?B m1) \<star>\<^sub>p (?B m2)) \<star>\<^sub>p e))"
      by (rule SepconAxiomatization.provable_sepcon_assoc1[OF S])
    have refl_e: "\<turnstile>\<^sub>p (e \<longrightarrow>\<^sub>p e)" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    have step3: "\<turnstile>\<^sub>p ((((?B m1) \<star>\<^sub>p (?B m2)) \<star>\<^sub>p e) \<longrightarrow>\<^sub>p ((?B m3) \<star>\<^sub>p e))"
      by (rule SepconAxiomatization.provable_sepcon_mono[OF S var_pos.prems refl_e])
    have step4: "\<turnstile>\<^sub>p (((?B m3) \<star>\<^sub>p e) \<longrightarrow>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m3)))"
      by (rule add2[OF Min S])
    have h12: "\<turnstile>\<^sub>p (((?B m1) \<star>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m2))) \<longrightarrow>\<^sub>p (((?B m1) \<star>\<^sub>p (?B m2)) \<star>\<^sub>p e))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min step1 step2])
    have h123: "\<turnstile>\<^sub>p (((?B m1) \<star>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m2))) \<longrightarrow>\<^sub>p ((?B m3) \<star>\<^sub>p e))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min h12 step3])
    have result: "\<turnstile>\<^sub>p (((?B m1) \<star>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m2))) \<longrightarrow>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m3)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min h123 step4])
    with Some show ?thesis by simp
  qed
next
  case (sepcon_pos p1 p2)
  have first: "\<turnstile>\<^sub>p (((C.build (PTree.elements m1)) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort' p1 m2)))) \<longrightarrow>\<^sub>p (C.build (PTree.elements (C.mark_sort' p1 m3))))"
    by (rule sepcon_pos.IH(1)[OF sepcon_pos.prems])
  have second: "\<turnstile>\<^sub>p (((C.build (PTree.elements m1)) \<star>\<^sub>p (C.build (PTree.elements
          (C.mark_sort' p2 (C.mark_sort' p1 m2))))) \<longrightarrow>\<^sub>p (C.build (PTree.elements
        (C.mark_sort' p2 (C.mark_sort' p1 m3)))))"
    by (rule sepcon_pos.IH(2)[OF first])
  from second show ?case by simp
qed

lemma L1_before3:
  assumes E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p (((C.build (PTree.elements (C.mark_sort p1))) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort p2)))) \<longrightarrow>\<^sub>p (C.build (PTree.elements (C.mark_sort (sepcon_pos p1 p2)))))"
proof -
  let ?m1 = "C.mark_sort' p1 PTree.empty"
  have base: "\<turnstile>\<^sub>p (((C.build (PTree.elements ?m1)) \<star>\<^sub>p (C.build (PTree.elements PTree.empty))) \<longrightarrow>\<^sub>p (C.build (PTree.elements ?m1)))"
    by (simp add: PTree.empty_def PTree.elements_def,
        rule EmpAxiomatization.provable_sepcon_emp_derives[OF E])
  have lifted: "\<turnstile>\<^sub>p (((C.build (PTree.elements ?m1)) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort' p2 PTree.empty)))) \<longrightarrow>\<^sub>p (C.build (PTree.elements (C.mark_sort' p2 ?m1))))"
    by (rule isabelle_L1_before3_aux[OF base])
  show ?thesis unfolding C.mark_sort_def by (simp add: lifted)
qed

lemma isabelle_L1_var:
  assumes E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p ((C.restore' (var_pos sp mark)) \<longrightarrow>\<^sub>p ((C.unmark_sort (var_pos sp mark)) \<star>\<^sub>p (C.build
        (PTree.elements (C.mark_sort (var_pos sp mark))))))"
proof (cases mark)
  case None
  show ?thesis unfolding C.restore'.simps C.unmark_sort_def C.unmark_sort'.simps
      C.mark_sort_def C.mark_sort'.simps None PTree.empty_def PTree.elements_def
    by (simp, rule EmpAxiomatization.provable_derives_sepcon_emp[OF E])
next
  case (Some p)
  let ?B = "C.build
    (PTree.elements (C.mark_sort (var_pos sp (Some p))))"
  have first: "\<turnstile>\<^sub>p (sp \<longrightarrow>\<^sub>p ?B)" by (rule L1_before1[OF E])
  have add_emp: "\<turnstile>\<^sub>p (?B \<longrightarrow>\<^sub>p (?B \<star>\<^sub>p emp))"
    by (rule EmpAxiomatization.provable_derives_sepcon_emp[OF E])
  have swap: "\<turnstile>\<^sub>p ((?B \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p (emp \<star>\<^sub>p ?B))"
    by (rule SepconAxiomatization.provable_sepcon_comm_impp[OF S])
  have one: "\<turnstile>\<^sub>p (sp \<longrightarrow>\<^sub>p (?B \<star>\<^sub>p emp))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min first add_emp])
  have result: "\<turnstile>\<^sub>p (sp \<longrightarrow>\<^sub>p (emp \<star>\<^sub>p ?B))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min one swap])
  from result Some show ?thesis
    by (simp only: C.restore'.simps C.unmark_sort_def C.unmark_sort'.simps option.case)
qed

end

lemma isabelle_L1_sepcon_mono:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and IH1: "\<turnstile>\<^sub>p (r1 \<longrightarrow>\<^sub>p (u1 \<star>\<^sub>p b1))"
    and IH2: "\<turnstile>\<^sub>p (r2 \<longrightarrow>\<^sub>p (u2 \<star>\<^sub>p b2))"
  shows "\<turnstile>\<^sub>p ((r1 \<star>\<^sub>p r2) \<longrightarrow>\<^sub>p ((u1 \<star>\<^sub>p b1) \<star>\<^sub>p (u2 \<star>\<^sub>p b2)))"
  by (rule SepconAxiomatization.provable_sepcon_mono[OF S IH1 IH2])

context
  assumes Min: "MinimumAxiomatization impp provable"
begin

lemma isabelle_L1_sepcon_finish:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p ((((C.unmark_sort p1) \<star>\<^sub>p (C.unmark_sort p2)) \<star>\<^sub>p ((C.build (PTree.elements (C.mark_sort p1))) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort p2))))) \<longrightarrow>\<^sub>p ((C.unmark_sort (sepcon_pos p1 p2)) \<star>\<^sub>p (C.build
        (PTree.elements (C.mark_sort (sepcon_pos p1 p2))))))"
proof -
  interpret S: SepconAxiomatization impp sepcon provable by fact
  have unmark: "\<turnstile>\<^sub>p (((C.unmark_sort p1) \<star>\<^sub>p (C.unmark_sort p2)) \<longrightarrow>\<^sub>p (C.unmark_sort (sepcon_pos p1 p2)))"
    by (rule L1_before2[OF Min S E])
  have marked: "\<turnstile>\<^sub>p (((C.build (PTree.elements (C.mark_sort p1))) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort p2)))) \<longrightarrow>\<^sub>p (C.build
        (PTree.elements (C.mark_sort (sepcon_pos p1 p2)))))"
    by (rule L1_before3[OF Min S E])
  show ?thesis
    by (rule S.provable_sepcon_mono[OF unmark marked])
qed

lemma isabelle_impp_trans3:
  assumes ab: "\<turnstile>\<^sub>p (a \<longrightarrow>\<^sub>p b)"
    and bc: "\<turnstile>\<^sub>p (b \<longrightarrow>\<^sub>p c)"
    and cd: "\<turnstile>\<^sub>p (c \<longrightarrow>\<^sub>p d)"
  shows "\<turnstile>\<^sub>p (a \<longrightarrow>\<^sub>p d)"
proof -
  have ac: "\<turnstile>\<^sub>p (a \<longrightarrow>\<^sub>p c)"
    by (rule MinimumAxiomatization.aux_minimun_rule02[
          where impp=impp and provable=provable and x=a and y=b and z=c,
          OF Min ab bc])
  show ?thesis
    by (rule MinimumAxiomatization.aux_minimun_rule02[
          where impp=impp and provable=provable and x=a and y=c and z=d,
          OF Min ac cd])
qed

lemma isabelle_L1_sepcon:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
    and IH1: "\<turnstile>\<^sub>p ((C.restore' p1) \<longrightarrow>\<^sub>p ((C.unmark_sort p1) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort p1)))))"
    and IH2: "\<turnstile>\<^sub>p ((C.restore' p2) \<longrightarrow>\<^sub>p ((C.unmark_sort p2) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort p2)))))"
  shows "\<turnstile>\<^sub>p ((C.restore' (sepcon_pos p1 p2)) \<longrightarrow>\<^sub>p ((C.unmark_sort (sepcon_pos p1 p2)) \<star>\<^sub>p (C.build
        (PTree.elements (C.mark_sort (sepcon_pos p1 p2))))))"
proof -
  let ?u1 = "C.unmark_sort p1"
  let ?u2 = "C.unmark_sort p2"
  let ?b1 = "C.build (PTree.elements (C.mark_sort p1))"
  let ?b2 = "C.build (PTree.elements (C.mark_sort p2))"
  have first: "\<turnstile>\<^sub>p (((C.restore' p1) \<star>\<^sub>p (C.restore' p2)) \<longrightarrow>\<^sub>p ((?u1 \<star>\<^sub>p ?b1) \<star>\<^sub>p (?u2 \<star>\<^sub>p ?b2)))"
    by (rule isabelle_L1_sepcon_mono[OF S IH1 IH2])
  have reorder: "\<turnstile>\<^sub>p (((?u1 \<star>\<^sub>p ?b1) \<star>\<^sub>p (?u2 \<star>\<^sub>p ?b2)) \<longrightarrow>\<^sub>p ((?u1 \<star>\<^sub>p ?u2) \<star>\<^sub>p (?b1 \<star>\<^sub>p ?b2)))"
    by (rule switch[where impp=impp and provable=provable and sepcon=sepcon,
          OF Min S])
  have finish: "\<turnstile>\<^sub>p (((?u1 \<star>\<^sub>p ?u2) \<star>\<^sub>p (?b1 \<star>\<^sub>p ?b2)) \<longrightarrow>\<^sub>p ((C.unmark_sort (sepcon_pos p1 p2)) \<star>\<^sub>p (C.build
          (PTree.elements (C.mark_sort (sepcon_pos p1 p2))))))"
    by (rule isabelle_L1_sepcon_finish[OF S E])
  have result: "\<turnstile>\<^sub>p (((C.restore' p1) \<star>\<^sub>p (C.restore' p2)) \<longrightarrow>\<^sub>p ((C.unmark_sort (sepcon_pos p1 p2)) \<star>\<^sub>p (C.build
          (PTree.elements (C.mark_sort (sepcon_pos p1 p2))))))"
    by (rule isabelle_impp_trans3[OF first reorder finish])
  from result show ?thesis by (simp only: C.restore'.simps)
qed

lemma L1:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p ((C.restore' tep) \<longrightarrow>\<^sub>p ((C.unmark_sort tep) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort tep)))))"
proof (induction tep)
  case (var_pos sp mark)
  show ?case by (rule isabelle_L1_var[OF Min S E])
next
  case (sepcon_pos p1 p2)
  show ?case
    by (rule isabelle_L1_sepcon[OF S E sepcon_pos.IH(1) sepcon_pos.IH(2)])
qed

end

lemma L2_before1:
  assumes E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p ((C.build (PTree.elements (C.mark_sort (var_pos sq (Some p))))) \<longrightarrow>\<^sub>p sq)"
proof -
  interpret E: EmpAxiomatization impp sepcon emp provable by fact
  show ?thesis
    unfolding C.mark_sort_def C.mark_sort'.simps PTree.get_empty option.case
      PTree.elements_set_empty
    by (simp, rule E.provable_sepcon_emp_derives)
qed

context
  assumes Min: "MinimumAxiomatization impp provable"
begin

lemma L2_before2:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p ((C.unmark_sort (sepcon_pos q1 q2)) \<longrightarrow>\<^sub>p ((C.unmark_sort q1) \<star>\<^sub>p (C.unmark_sort q2)))"
proof -
  interpret LU: ProofTheoryPatternsP.LeftUnit impp provable emp sepcon
    by (rule sepcon_LU[OF Min S E])
  interpret RU: ProofTheoryPatternsP.RightUnit impp provable emp sepcon
    by (rule sepcon_RU[OF E])
  show ?thesis unfolding C.unmark_sort_def C.unmark_sort'.simps
    by (cases "C.unmark_sort' q1"; cases "C.unmark_sort' q2";
        simp add: LU.left_unit2 RU.right_unit2 MinimumAxiomatization.provable_impp_refl[OF Min])
qed

lemma isabelle_L2_before3_aux:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and h: "\<turnstile>\<^sub>p ((C.build (PTree.elements m3)) \<longrightarrow>\<^sub>p ((C.build (PTree.elements m1)) \<star>\<^sub>p (C.build (PTree.elements m2))))"
  shows "\<turnstile>\<^sub>p ((C.build (PTree.elements (C.mark_sort' p m3))) \<longrightarrow>\<^sub>p ((C.build (PTree.elements m1)) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort' p m2)))))"
  using h
proof (induction p arbitrary: m1 m2 m3)
  case (var_pos e mark)
  show ?case
  proof (cases mark)
    case None
    with var_pos.prems show ?thesis by simp
  next
    case (Some pos)
    let ?B = "\<lambda>m. C.build (PTree.elements m)"
    have step1: "\<turnstile>\<^sub>p ((?B (C.mark_sort' (var_pos e (Some pos)) m3)) \<longrightarrow>\<^sub>p ((?B m3) \<star>\<^sub>p e))"
      by (rule add1[OF Min S])
    have refl_e: "\<turnstile>\<^sub>p (e \<longrightarrow>\<^sub>p e)" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    have step2: "\<turnstile>\<^sub>p (((?B m3) \<star>\<^sub>p e) \<longrightarrow>\<^sub>p (((?B m1) \<star>\<^sub>p (?B m2)) \<star>\<^sub>p e))"
      by (rule SepconAxiomatization.provable_sepcon_mono[OF S var_pos.prems refl_e])
    have step3: "\<turnstile>\<^sub>p ((((?B m1) \<star>\<^sub>p (?B m2)) \<star>\<^sub>p e) \<longrightarrow>\<^sub>p ((?B m1) \<star>\<^sub>p ((?B m2) \<star>\<^sub>p e)))"
      by (rule SeparationLogic.provable_sepcon_assoc2[OF Min S])
    have refl1: "\<turnstile>\<^sub>p ((?B m1) \<longrightarrow>\<^sub>p (?B m1))"
      by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    have add_m2: "\<turnstile>\<^sub>p (((?B m2) \<star>\<^sub>p e) \<longrightarrow>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m2)))"
      by (rule add2[OF Min S])
    have step4: "\<turnstile>\<^sub>p (((?B m1) \<star>\<^sub>p ((?B m2) \<star>\<^sub>p e)) \<longrightarrow>\<^sub>p ((?B m1) \<star>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m2))))"
      by (rule SepconAxiomatization.provable_sepcon_mono[OF S refl1 add_m2])
    have h12: "\<turnstile>\<^sub>p ((?B (C.mark_sort' (var_pos e (Some pos)) m3)) \<longrightarrow>\<^sub>p (((?B m1) \<star>\<^sub>p (?B m2)) \<star>\<^sub>p e))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min step1 step2])
    have h123: "\<turnstile>\<^sub>p ((?B (C.mark_sort' (var_pos e (Some pos)) m3)) \<longrightarrow>\<^sub>p ((?B m1) \<star>\<^sub>p ((?B m2) \<star>\<^sub>p e)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min h12 step3])
    have result: "\<turnstile>\<^sub>p ((?B (C.mark_sort' (var_pos e (Some pos)) m3)) \<longrightarrow>\<^sub>p ((?B m1) \<star>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m2))))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[
            where x="?B (C.mark_sort' (var_pos e (Some pos)) m3)"
              and y="(?B m1) \<star>\<^sub>p ((?B m2) \<star>\<^sub>p e)"
              and z="(?B m1) \<star>\<^sub>p (?B (C.mark_sort' (var_pos e (Some pos)) m2))",
            OF Min h123 step4])
    with Some show ?thesis by simp
  qed
next
  case (sepcon_pos p1 p2)
  have first: "\<turnstile>\<^sub>p ((C.build (PTree.elements (C.mark_sort' p1 m3))) \<longrightarrow>\<^sub>p ((C.build (PTree.elements m1)) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort' p1 m2)))))"
    by (rule sepcon_pos.IH(1)[OF sepcon_pos.prems])
  have second: "\<turnstile>\<^sub>p ((C.build (PTree.elements
        (C.mark_sort' p2 (C.mark_sort' p1 m3)))) \<longrightarrow>\<^sub>p ((C.build (PTree.elements m1)) \<star>\<^sub>p (C.build (PTree.elements
          (C.mark_sort' p2 (C.mark_sort' p1 m2))))))"
    by (rule sepcon_pos.IH(2)[OF first])
  from second show ?case by simp
qed

lemma L2_before3:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p ((C.build (PTree.elements (C.mark_sort (sepcon_pos q1 q2)))) \<longrightarrow>\<^sub>p ((C.build (PTree.elements (C.mark_sort q1))) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort q2)))))"
proof -
  let ?m1 = "C.mark_sort' q1 PTree.empty"
  have base: "\<turnstile>\<^sub>p ((C.build (PTree.elements ?m1)) \<longrightarrow>\<^sub>p ((C.build (PTree.elements ?m1)) \<star>\<^sub>p (C.build (PTree.elements PTree.empty))))"
    by (simp add: PTree.empty_def PTree.elements_def,
        rule EmpAxiomatization.provable_derives_sepcon_emp[OF E])
  have lifted: "\<turnstile>\<^sub>p ((C.build (PTree.elements (C.mark_sort' q2 ?m1))) \<longrightarrow>\<^sub>p ((C.build (PTree.elements ?m1)) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort' q2 PTree.empty)))))"
    by (rule isabelle_L2_before3_aux[OF S base])
  show ?thesis unfolding C.mark_sort_def by (simp add: lifted)
qed

lemma L2:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p (((C.unmark_sort teq) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort teq)))) \<longrightarrow>\<^sub>p (C.restore' teq))"
proof (induction teq)
  case (var_pos sq mark)
  show ?case
  proof (cases mark)
    case None
    show ?thesis unfolding C.restore'.simps C.unmark_sort_def C.unmark_sort'.simps
        C.mark_sort_def C.mark_sort'.simps None PTree.empty_def PTree.elements_def
      by (simp, rule EmpAxiomatization.provable_sepcon_emp_derives[OF E])
  next
    case (Some p)
    let ?B = "C.build
      (PTree.elements (C.mark_sort (var_pos sq (Some p))))"
    have swap: "\<turnstile>\<^sub>p ((emp \<star>\<^sub>p ?B) \<longrightarrow>\<^sub>p (?B \<star>\<^sub>p emp))"
      by (rule SepconAxiomatization.provable_sepcon_comm_impp[OF S])
    have elim: "\<turnstile>\<^sub>p ((?B \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p ?B)"
      by (rule EmpAxiomatization.provable_sepcon_emp_derives[OF E])
    have final: "\<turnstile>\<^sub>p (?B \<longrightarrow>\<^sub>p sq)" by (rule L2_before1[OF E])
    have result: "\<turnstile>\<^sub>p ((emp \<star>\<^sub>p ?B) \<longrightarrow>\<^sub>p sq)"
      by (rule isabelle_impp_trans3[OF Min swap elim final])
    from result Some show ?thesis
      unfolding C.restore'.simps C.unmark_sort_def C.unmark_sort'.simps by simp
  qed
next
  case (sepcon_pos q1 q2)
  let ?u1 = "C.unmark_sort q1"
  let ?u2 = "C.unmark_sort q2"
  let ?b1 = "C.build (PTree.elements (C.mark_sort q1))"
  let ?b2 = "C.build (PTree.elements (C.mark_sort q2))"
  have unmark: "\<turnstile>\<^sub>p ((C.unmark_sort (sepcon_pos q1 q2)) \<longrightarrow>\<^sub>p (?u1 \<star>\<^sub>p ?u2))"
    by (rule L2_before2[OF S E])
  have marked: "\<turnstile>\<^sub>p ((C.build (PTree.elements (C.mark_sort (sepcon_pos q1 q2)))) \<longrightarrow>\<^sub>p (?b1 \<star>\<^sub>p ?b2))"
    by (rule L2_before3[OF S E])
  have first: "\<turnstile>\<^sub>p (((C.unmark_sort (sepcon_pos q1 q2)) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort (sepcon_pos q1 q2))))) \<longrightarrow>\<^sub>p ((?u1 \<star>\<^sub>p ?u2) \<star>\<^sub>p (?b1 \<star>\<^sub>p ?b2)))"
    by (rule SepconAxiomatization.provable_sepcon_mono[
          where impp=impp and sepcon=sepcon and provable=provable,
          OF S unmark marked])
  have reorder: "\<turnstile>\<^sub>p (((?u1 \<star>\<^sub>p ?u2) \<star>\<^sub>p (?b1 \<star>\<^sub>p ?b2)) \<longrightarrow>\<^sub>p ((?u1 \<star>\<^sub>p ?b1) \<star>\<^sub>p (?u2 \<star>\<^sub>p ?b2)))"
    by (rule switch[where impp=impp and provable=provable and sepcon=sepcon,
          OF Min S])
  have finish: "\<turnstile>\<^sub>p (((?u1 \<star>\<^sub>p ?b1) \<star>\<^sub>p (?u2 \<star>\<^sub>p ?b2)) \<longrightarrow>\<^sub>p ((C.restore' q1) \<star>\<^sub>p (C.restore' q2)))"
    by (rule SepconAxiomatization.provable_sepcon_mono[
          where impp=impp and sepcon=sepcon and provable=provable,
          OF S sepcon_pos.IH(1) sepcon_pos.IH(2)])
  have result: "\<turnstile>\<^sub>p (((C.unmark_sort (sepcon_pos q1 q2)) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort (sepcon_pos q1 q2))))) \<longrightarrow>\<^sub>p ((C.restore' q1) \<star>\<^sub>p (C.restore' q2)))"
    by (rule isabelle_impp_trans3[OF Min first reorder finish])
  from result show ?case by (simp only: C.restore'.simps)
qed

lemma L3:
  assumes eq: "m1 = m2"
  shows "\<turnstile>\<^sub>p ((C.build (PTree.elements m1)) \<longrightarrow>\<^sub>p (C.build (PTree.elements m2)))"
  using eq by (simp add: MinimumAxiomatization.provable_impp_refl[OF Min])

lemma cancel_sound:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
    and same: "C.cancel_same tep teq"
    and different: "\<turnstile>\<^sub>p (C.cancel_different tep teq)"
  shows "\<turnstile>\<^sub>p (C.restore tep teq)"
proof -
  have same': "C.mark_sort tep = C.mark_sort teq"
    using same unfolding C.cancel_same_def by simp
  have marked: "\<turnstile>\<^sub>p ((C.build (PTree.elements (C.mark_sort tep))) \<longrightarrow>\<^sub>p (C.build (PTree.elements (C.mark_sort teq))))"
    by (rule L3[OF same'])
  have residual: "\<turnstile>\<^sub>p ((C.unmark_sort tep) \<longrightarrow>\<^sub>p (C.unmark_sort teq))"
    using different unfolding C.cancel_different_def .
  have middle: "\<turnstile>\<^sub>p (((C.unmark_sort tep) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort tep)))) \<longrightarrow>\<^sub>p ((C.unmark_sort teq) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort teq)))))"
    by (rule SepconAxiomatization.provable_sepcon_mono[
          where impp=impp and sepcon=sepcon and provable=provable,
          OF S residual marked])
  have left: "\<turnstile>\<^sub>p ((C.restore' tep) \<longrightarrow>\<^sub>p ((C.unmark_sort tep) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort tep)))))"
    by (rule L1[OF Min S E])
  have right: "\<turnstile>\<^sub>p (((C.unmark_sort teq) \<star>\<^sub>p (C.build (PTree.elements (C.mark_sort teq)))) \<longrightarrow>\<^sub>p (C.restore' teq))"
    by (rule L2[OF S E])
  have result: "\<turnstile>\<^sub>p ((C.restore' tep) \<longrightarrow>\<^sub>p (C.restore' teq))"
    by (rule isabelle_impp_trans3[OF Min left middle right])
  from result show ?thesis by (simp only: C.restore_def)
qed

end

end

end
