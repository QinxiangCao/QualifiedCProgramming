theory P020_1994B_fun_game_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
    "Strategy_string.Stdlib_StringLib"
begin

definition BinaryCharacterXor :: "int \<Rightarrow> int \<Rightarrow> int" where
  "BinaryCharacterXor x y = (if x = y then 48 else 49)"

definition OneGameAction :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "OneGameAction before after \<longleftrightarrow> (\<exists>l r.
    (0 \<le> l \<and> l \<le> r) \<and> r < Zlength before \<and>
    Zlength after = Zlength before \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength before \<longrightarrow>
      Znth i after 0 = (if l \<le> i \<and> i \<le> r
        then BinaryCharacterXor (Znth i before 48) (Znth (i-l) before 48)
        else Znth i before 0)))"

definition Pre :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Pre s t \<longleftrightarrow> (1 \<le> Zlength s \<and> Zlength s \<le> 200000) \<and>
    Zlength t = Zlength s \<and> list_all (\<lambda>c. c=48 \<or> c=49) s \<and>
    list_all (\<lambda>c. c=48 \<or> c=49) t"

definition Spec :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec s t out \<longleftrightarrow> (out=0 \<or> out=1) \<and>
    (out=1 \<longleftrightarrow> rtranclp OneGameAction s t)"

lemma zlength_replace_znth__game_semantics:
  fixes l :: "'a list" and n :: int and v :: 'a
  shows "Zlength (replace_Znth n v l) = Zlength l"
  by (simp add: replace_Znth_def replace_nth_def)

lemma binary_character_xor_zero__game_semantics:
  fixes x :: int
  assumes "x=48 \<or> x=49"
  shows "BinaryCharacterXor x 48 = x"
  using assms by (auto simp: BinaryCharacterXor_def)

lemma binary_character_xor_one_diff__game_semantics:
  fixes x y :: int
  assumes "x=48 \<or> x=49" "y=48 \<or> y=49" "x \<noteq> y"
  shows "BinaryCharacterXor x 49 = y"
  using assms by (auto simp: BinaryCharacterXor_def)

lemma one_game_action_preserves_zero_prefix__game_semantics:
  fixes before after :: "int list" and bound :: int
  assumes B: "0 \<le> bound \<and> bound \<le> Zlength before"
    and Z: "\<forall>k. 0 \<le> k \<and> k < bound \<longrightarrow> Znth k before 0 = 48"
    and A: "OneGameAction before after"
  shows "Zlength after = Zlength before \<and>
    (\<forall>k. 0 \<le> k \<and> k < bound \<longrightarrow> Znth k after 0 = 48)"
proof -
  obtain l r where LR: "0 \<le> l \<and> l \<le> r" and R: "r < Zlength before"
    and L: "Zlength after = Zlength before"
    and P: "\<forall>i. 0 \<le> i \<and> i < Zlength before \<longrightarrow>
      Znth i after 0 = (if l \<le> i \<and> i \<le> r then
        BinaryCharacterXor (Znth i before 48) (Znth (i-l) before 48) else Znth i before 0)"
    using A unfolding OneGameAction_def by blast
  have K: "Znth k after 0 = 48" if H: "0 \<le> k \<and> k < bound" for k
  proof -
    have KB: "0 \<le> k" "k < Zlength before" using B H by linarith+
    note PK = P[rule_format, OF conjI[OF KB]]
    show ?thesis
    proof (cases "l \<le> k \<and> k \<le> r")
      case True
      have SB: "0 \<le> k-l" "k-l < Zlength before" "k-l < bound"
        using LR B H True by linarith+
      have ZK: "Znth k before 0=48" using Z H by blast
      have ZS: "Znth (k-l) before 0=48" using Z SB by blast
      have D1: "Znth k before 48 = Znth k before 0" by (rule Znth_indep[OF KB])
      have D2: "Znth (k-l) before 48 = Znth (k-l) before 0" by (rule Znth_indep[OF SB(1,2)])
      show ?thesis using PK True D1 D2 ZK ZS by (simp add: BinaryCharacterXor_def)
    next
      case False then show ?thesis using PK Z H by auto
    qed
  qed
  show ?thesis using L K by blast
qed

lemma game_reachable_preserves_zero_prefix__game_semantics:
  fixes before after :: "int list" and bound :: int
  assumes B: "0 \<le> bound \<and> bound \<le> Zlength before"
    and Z: "\<forall>k. 0 \<le> k \<and> k < bound \<longrightarrow> Znth k before 0=48"
    and R: "rtranclp OneGameAction before after"
  shows "Zlength after = Zlength before \<and>
    (\<forall>k. 0 \<le> k \<and> k < bound \<longrightarrow> Znth k after 0=48)"
  using R
proof (induction rule: rtranclp_induct)
  case base then show ?case using Z by simp
next
  case (step y z)
  have Y: "0 \<le> bound \<and> bound \<le> Zlength y" using B step.IH by simp
  have ZY: "\<forall>k. 0 \<le> k \<and> k < bound \<longrightarrow> Znth k y 0=48" using step.IH by blast
  have H: "Zlength z=Zlength y \<and> (\<forall>k. 0 \<le> k \<and> k < bound \<longrightarrow> Znth k z 0=48)"
    by (rule one_game_action_preserves_zero_prefix__game_semantics[OF Y ZY step.hyps(2)])
  show ?case using step.IH H by simp
qed

lemma one_game_action_toggle_after_first_one__game_semantics:
  fixes before :: "int list" and i q desired :: int
  assumes I: "0 \<le> i \<and> i < q" and Q: "q < Zlength before"
    and F: "Znth i before 0=49"
    and Z: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k before 0=48"
    and B: "\<forall>k. 0 \<le> k \<and> k < Zlength before \<longrightarrow> Znth k before 0=48 \<or> Znth k before 0=49"
    and D: "desired=48 \<or> desired=49" and N: "Znth q before 0 \<noteq> desired"
  shows "OneGameAction before (replace_Znth q desired before)"
proof -
  have QR: "0 \<le> q" "q < Zlength before" using I Q by linarith+
  have POINT: "Znth k (replace_Znth q desired before) 0 =
    (if q-i \<le> k \<and> k \<le> q then
      BinaryCharacterXor (Znth k before 48) (Znth (k-(q-i)) before 48) else Znth k before 0)"
    if K: "0 \<le> k \<and> k < Zlength before" for k
  proof (cases "k=q")
    case True
    have IR: "0 \<le> i" "i < Zlength before" using I Q by linarith+
    have BQ: "Znth q before 0=48 \<or> Znth q before 0=49" using B QR by blast
    have X: "BinaryCharacterXor (Znth q before 0) 49=desired"
      by (rule binary_character_xor_one_diff__game_semantics[OF BQ D N])
    show ?thesis using True I F X Znth_indep[OF QR, of 48 0]
      Znth_indep[OF IR, of 48 0] Znth_replace_Znth_Same[OF QR, of desired 0]
      by (simp add: algebra_simps)
  next
    case False
    have U: "Znth k (replace_Znth q desired before) 0=Znth k before 0"
      by (rule Znth_replace_Znth_Diff[OF QR]) (use K False in auto)
    show ?thesis
    proof (cases "q-i \<le> k \<and> k \<le> q")
      case True
      have SR: "0 \<le> k-(q-i)" "k-(q-i) < Zlength before" "k-(q-i) < i"
        using I Q K False True by linarith+
      have ZS: "Znth (k-(q-i)) before 0=48" using Z SR by blast
      have BK: "Znth k before 0=48 \<or> Znth k before 0=49" using B K by blast
      show ?thesis using U True ZS Znth_indep[OF SR(1,2), of 48 0]
        Znth_indep[OF K[THEN conjunct1] K[THEN conjunct2], of 48 0]
        binary_character_xor_zero__game_semantics[OF BK] by simp
    next
      case False
      show ?thesis by (simp only: if_not_P[OF False] U)
    qed
  qed
  show ?thesis unfolding OneGameAction_def
    apply (rule exI[where x="q-i"])
    apply (rule exI[where x=q])
    using I Q POINT zlength_replace_znth__game_semantics[where n=q and v=desired and l=before]
    by (auto; linarith)
qed

lemma game_reachable_match_suffix_count__game_semantics:
  fixes source target :: "int list" and i :: int and m :: nat
  assumes I: "0 \<le> i \<and> i < Zlength source"
    and L: "Zlength target=Zlength source" and F: "Znth i source 0=49"
    and Z: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k source 0=48"
    and BS: "\<forall>k. 0 \<le> k \<and> k < Zlength source \<longrightarrow> Znth k source 0=48 \<or> Znth k source 0=49"
    and BT: "\<forall>k. 0 \<le> k \<and> k < Zlength target \<longrightarrow> Znth k target 0=48 \<or> Znth k target 0=49"
    and M: "i+1+int m \<le> Zlength source"
  shows "\<exists>current. rtranclp OneGameAction source current \<and>
    Zlength current=Zlength source \<and>
    (\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k current 0=48) \<and>
    Znth i current 0=49 \<and>
    (\<forall>k. 0 \<le> k \<and> k < Zlength current \<longrightarrow> Znth k current 0=48 \<or> Znth k current 0=49) \<and>
    (\<forall>k. i < k \<and> k < i+1+int m \<longrightarrow> Znth k current 0=Znth k target 0)"
  using M
proof (induction m)
  case 0
  show ?case using Z F BS by (intro exI[where x=source]) auto
next
  case (Suc m)
  have MM: "i+1+int m \<le> Zlength source" using Suc.prems by (simp; linarith)
  obtain cur where R: "rtranclp OneGameAction source cur" and CL: "Zlength cur=Zlength source"
    and CZ: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k cur 0=48"
    and CF: "Znth i cur 0=49"
    and CB: "\<forall>k. 0 \<le> k \<and> k < Zlength cur \<longrightarrow> Znth k cur 0=48 \<or> Znth k cur 0=49"
    and MATCH: "\<forall>k. i < k \<and> k < i+1+int m \<longrightarrow> Znth k cur 0=Znth k target 0"
    using Suc.IH[OF MM] by blast
  let ?q = "i+1+int m"
  have Q0: "0 \<le> ?q" using I by simp
  have QC: "?q < Zlength cur" using CL Suc.prems by (simp; linarith)
  have QT: "?q < Zlength target" using L Suc.prems by (simp; linarith)
  have QI: "i < ?q" by simp
  note QR = Q0 QC QT QI
  show ?case
  proof (cases "Znth ?q cur 0=Znth ?q target 0")
    case True
    have NEW: "\<forall>k. i < k \<and> k < i+1+int (Suc m) \<longrightarrow> Znth k cur 0=Znth k target 0"
    proof (intro allI impI)
      fix k assume K: "i < k \<and> k < i+1+int (Suc m)"
      show "Znth k cur 0=Znth k target 0"
        using True MATCH K by (cases "k=?q"; auto; linarith)
    qed
    show ?thesis using R CL CZ CF CB NEW by (intro exI[where x=cur]) blast
  next
    case False
    let ?new = "replace_Znth ?q (Znth ?q target 0) cur"
    have IQ: "0 \<le> i \<and> i < ?q" using I QR by simp
    have TB: "Znth ?q target 0=48 \<or> Znth ?q target 0=49" using BT QR by blast
    have A: "OneGameAction cur ?new"
      by (rule one_game_action_toggle_after_first_one__game_semantics[OF IQ QR(2) CF CZ CB TB False])
    have NR: "rtranclp OneGameAction source ?new" by (rule rtranclp.rtrancl_into_rtrancl[OF R A])
    have NL: "Zlength ?new=Zlength source"
      by (simp only: zlength_replace_znth__game_semantics CL)
    have SAME: "Znth ?q ?new 0=Znth ?q target 0" by (rule Znth_replace_Znth_Same[OF QR(1,2)])
    have DIFF: "Znth k ?new 0=Znth k cur 0" if "0 \<le> k" "k < Zlength cur" "k \<noteq> ?q" for k
      by (rule Znth_replace_Znth_Diff[OF QR(1,2) that(1,2)]) (use that in auto)
    have NZ: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k ?new 0=48"
    proof (intro allI impI)
      fix k assume K: "0 \<le> k \<and> k < i"
      have KL: "k < Zlength cur" using I CL K by linarith
      have KN: "k \<noteq> ?q" using K QI by linarith
      have E: "Znth k ?new 0=Znth k cur 0" by (rule DIFF[OF K[THEN conjunct1] KL KN])
      have CK: "Znth k cur 0=48" by (rule CZ[THEN spec, of k, THEN mp, OF K])
      show "Znth k ?new 0=48" by (simp only: E CK)
    qed
    have IL: "i < Zlength cur" using I CL by linarith
    have IN: "i \<noteq> ?q" using QI by linarith
    have IE: "Znth i ?new 0=Znth i cur 0" by (rule DIFF[OF I[THEN conjunct1] IL IN])
    have NF: "Znth i ?new 0=49" by (simp only: IE CF)
    have NB: "\<forall>k. 0 \<le> k \<and> k < Zlength ?new \<longrightarrow> Znth k ?new 0=48 \<or> Znth k ?new 0=49"
    proof (intro allI impI)
      fix k assume K: "0 \<le> k \<and> k < Zlength ?new"
      show "Znth k ?new 0=48 \<or> Znth k ?new 0=49"
      proof (cases "k=?q")
        case True
        show ?thesis by (simp only: True SAME; fact TB)
      next
        case False
        have KL: "k < Zlength cur" using K NL CL by linarith
        have KR: "0 \<le> k \<and> k < Zlength cur" using K KL by (intro conjI) auto
        have CBK: "Znth k cur 0=48 \<or> Znth k cur 0=49"
          by (rule CB[THEN spec, of k, THEN mp, OF KR])
        have E: "Znth k ?new 0=Znth k cur 0"
          by (rule DIFF[OF K[THEN conjunct1] KL False])
        show ?thesis by (simp only: E; fact CBK)
      qed
    qed
    have NM: "\<forall>k. i < k \<and> k < i+1+int (Suc m) \<longrightarrow> Znth k ?new 0=Znth k target 0"
    proof (intro allI impI)
      fix k assume K: "i < k \<and> k < i+1+int (Suc m)"
      show "Znth k ?new 0=Znth k target 0"
      proof (cases "k=?q")
        case True then show ?thesis using SAME by simp
      next
        case False
        have K0: "0 \<le> k" using K I by linarith
        have KL: "k < Zlength cur" using K QC False by (simp; linarith)
        have KM: "i < k \<and> k < i+1+int m" using K False by (simp; linarith)
        have MK: "Znth k cur 0=Znth k target 0"
          by (rule MATCH[THEN spec, of k, THEN mp, OF KM])
        have E: "Znth k ?new 0=Znth k cur 0" by (rule DIFF[OF K0 KL False])
        show ?thesis by (simp only: E MK)
      qed
    qed
    show ?thesis
    proof (rule exI[where x="?new"], intro conjI)
      show "rtranclp OneGameAction source ?new" by (fact NR)
      show "Zlength ?new=Zlength source" by (fact NL)
      show "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k ?new 0=48" by (fact NZ)
      show "Znth i ?new 0=49" by (fact NF)
      show "\<forall>k. 0 \<le> k \<and> k < Zlength ?new \<longrightarrow> Znth k ?new 0=48 \<or> Znth k ?new 0=49" by (fact NB)
      show "\<forall>k. i < k \<and> k < i+1+int (Suc m) \<longrightarrow> Znth k ?new 0=Znth k target 0" by (fact NM)
    qed
  qed
qed

lemma one_game_action_clear_through_first_one__game_semantics:
  fixes before after :: "int list" and i :: int
  assumes I: "0 \<le> i \<and> i < Zlength before"
    and L: "Zlength after=Zlength before"
    and Z: "\<forall>k. 0 \<le> k \<and> k \<le> i \<longrightarrow> Znth k after 0=48"
    and S: "\<forall>k. i < k \<and> k < Zlength before \<longrightarrow> Znth k after 0=Znth k before 0"
  shows "OneGameAction before after"
proof -
  have P: "Znth k after 0=(if 0 \<le> k \<and> k \<le> i then
    BinaryCharacterXor (Znth k before 48) (Znth (k-0) before 48) else Znth k before 0)"
    if K: "0 \<le> k \<and> k < Zlength before" for k
    using Z S K by (auto simp: BinaryCharacterXor_def)
  show ?thesis unfolding OneGameAction_def
    apply (rule exI[where x=0])
    apply (rule exI[where x=i])
    using I L P by auto
qed

lemma game_reachable_from_first_one__game_semantics:
  fixes source target :: "int list" and i :: int
  assumes I: "0 \<le> i \<and> i < Zlength source"
    and L: "Zlength target=Zlength source" and F: "Znth i source 0=49"
    and ZS: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k source 0=48"
    and BS: "\<forall>k. 0 \<le> k \<and> k < Zlength source \<longrightarrow> Znth k source 0=48 \<or> Znth k source 0=49"
    and BT: "\<forall>k. 0 \<le> k \<and> k < Zlength target \<longrightarrow> Znth k target 0=48 \<or> Znth k target 0=49"
    and ZT: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k target 0=48"
  shows "rtranclp OneGameAction source target"
proof -
  let ?m = "nat (Zlength source-i-1)"
  have m_nonnegative: "0 \<le> Zlength source-i-1" using I by linarith
  have m_cast: "int ?m=Zlength source-i-1" by (rule nat_0_le[OF m_nonnegative])
  have m_length: "i+1+int ?m=Zlength source"
    by (simp only: m_cast; linarith)
  have MB: "i+1+int ?m \<le> Zlength source" using m_length by simp
  obtain cur where R: "rtranclp OneGameAction source cur" and CL: "Zlength cur=Zlength source"
    and CZ: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k cur 0=48"
    and CF: "Znth i cur 0=49"
    and CB: "\<forall>k. 0 \<le> k \<and> k < Zlength cur \<longrightarrow> Znth k cur 0=48 \<or> Znth k cur 0=49"
    and MATCH: "\<forall>k. i < k \<and> k < i+1+int ?m \<longrightarrow> Znth k cur 0=Znth k target 0"
    using game_reachable_match_suffix_count__game_semantics[OF I L F ZS BS BT MB] by blast
  have IT: "0 \<le> i \<and> i < Zlength target" using I L by linarith
  have TI: "Znth i target 0=48 \<or> Znth i target 0=49"
    by (rule BT[THEN spec, of i, THEN mp, OF IT])
  show ?thesis
  proof (cases "Znth i target 0=48")
    case True
    note target_i_zero = True
    have IC: "0 \<le> i \<and> i < Zlength cur" using I CL by simp
    have LC: "Zlength target=Zlength cur" using L CL by simp
    have Z: "\<forall>k. 0 \<le> k \<and> k \<le> i \<longrightarrow> Znth k target 0=48"
    proof (intro allI impI)
      fix k assume K: "0 \<le> k \<and> k \<le> i"
      show "Znth k target 0=48"
      proof (cases "k=i")
        case True
        show ?thesis by (simp only: True target_i_zero)
      next
        case False
        have KR: "0 \<le> k \<and> k < i" using K False by linarith
        show ?thesis by (rule ZT[THEN spec, of k, THEN mp, OF KR])
      qed
    qed
    have S: "\<forall>k. i < k \<and> k < Zlength cur \<longrightarrow> Znth k target 0=Znth k cur 0"
    proof (intro allI impI)
      fix k assume K: "i < k \<and> k < Zlength cur"
      have KR: "i < k \<and> k < i+1+int ?m" using K CL m_length by linarith
      have MK: "Znth k cur 0=Znth k target 0"
        by (rule MATCH[THEN spec, of k, THEN mp, OF KR])
      show "Znth k target 0=Znth k cur 0" by (rule sym[OF MK])
    qed
    have A: "OneGameAction cur target" by (rule one_game_action_clear_through_first_one__game_semantics[OF IC LC Z S])
    show ?thesis by (rule rtranclp.rtrancl_into_rtrancl[OF R A])
  next
    case False
    have T: "Znth i target 0=49" using TI False by blast
    have E: "cur=target"
    proof (rule list_eq_ext[where d=0, THEN iffD2], intro conjI)
      show "Zlength cur=Zlength target" using CL L by simp
      show "\<forall>k. 0 \<le> k \<and> k < Zlength cur \<longrightarrow> Znth k cur 0=Znth k target 0"
      proof (intro allI impI)
        fix k assume K: "0 \<le> k \<and> k < Zlength cur"
        show "Znth k cur 0=Znth k target 0"
        proof (cases "k<i")
          case True
          have KR: "0 \<le> k \<and> k < i" using K True by (intro conjI) auto
          have CK: "Znth k cur 0=48" by (rule CZ[THEN spec, of k, THEN mp, OF KR])
          have TK: "Znth k target 0=48" by (rule ZT[THEN spec, of k, THEN mp, OF KR])
          show ?thesis by (simp only: CK TK)
        next
          case False
          note not_before = False
          show ?thesis
          proof (cases "k=i")
            case True
            show ?thesis by (simp only: True CF T)
          next
            case False
            have KR: "i < k \<and> k < i+1+int ?m"
              using K not_before False m_length CL by linarith
            show ?thesis by (rule MATCH[THEN spec, of k, THEN mp, OF KR])
          qed
        qed
      qed
    qed
    show ?thesis using R E by simp
  qed
qed

end
