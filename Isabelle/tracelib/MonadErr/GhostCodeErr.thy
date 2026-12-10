theory GhostCodeErr
  imports MonadLib.MonadErrHoarePartial
begin

type_synonym ('s,'g,'a) programG = "('s\<times>'g,'a) program"

definition liftG :: "('s,'a) program \<Rightarrow> ('s,'g,'a) programG" where
  "liftG p = \<lparr>MonadErr.M.nrm=(\<lambda>(s1,g1) a (s2,g2). MonadErr.nrm p s1 a s2 \<and> g2=g1),
    MonadErr.M.err=(\<lambda>(s,_). MonadErr.err p s)\<rparr>"

definition Gupdate :: "('s\<Rightarrow>'g\<Rightarrow>'g\<Rightarrow>bool) \<Rightarrow> ('s,'g,unit) programG" where
  "Gupdate f = \<lparr>MonadErr.M.nrm=(\<lambda>(s1,g1) _ (s2,g2). s1=s2 \<and> f s1 g1 g2),
    MonadErr.M.err=(\<lambda>_. False)\<rparr>"

definition Gupdate_live :: "('s\<Rightarrow>'g\<Rightarrow>'g\<Rightarrow>bool) \<Rightarrow> bool" where
  "Gupdate_live f \<longleftrightarrow> (\<forall>s g1. \<exists>g2. f s g1 g2)"

definition Gequiv :: "('s,'a) program \<Rightarrow> ('s,'g,'a) programG \<Rightarrow> bool" where
  "Gequiv c c' \<longleftrightarrow>
    (\<forall>s1 a s2 g1. MonadErr.nrm c s1 a s2 \<longleftrightarrow> (\<exists>g2. MonadErr.nrm c' (s1,g1) a (s2,g2))) \<and>
    (\<forall>s g. MonadErr.err c s \<longleftrightarrow> MonadErr.err c' (s,g))"

lemma Gequiv_proequiv:
  "ProgramPO.equiv c0 c1 \<Longrightarrow> ProgramPO.equiv c0' c1' \<Longrightarrow>
    Gequiv c0 c0' \<longleftrightarrow> Gequiv c1 c1'"
  by (simp add: program_equiv_is_record_equality)

lemma Gequiv_liftG: "Gequiv c (liftG c)"
  unfolding Gequiv_def liftG_def by auto

lemma Gequiv_ret: "Gequiv (MonadErr.ret a) (MonadErr.ret a)"
  unfolding Gequiv_def MonadErr.ret_def by auto

lemma Gequiv_bind:
  assumes first: "Gequiv c1 c1'" and second: "\<And>a. Gequiv (c2 a) (c2' a)"
  shows "Gequiv (MonadErr.bind c1 c2) (MonadErr.bind c1' c2')"
proof -
  have normal_first: "MonadErr.nrm c1 s a t \<longleftrightarrow> (\<exists>h. MonadErr.nrm c1' (s,g) a (t,h))" for s a t g
    using first unfolding Gequiv_def by blast
  have error_first: "MonadErr.err c1 s \<longleftrightarrow> MonadErr.err c1' (s,g)" for s g
    using first unfolding Gequiv_def by blast
  have normal_second: "MonadErr.nrm (c2 a) s b t \<longleftrightarrow> (\<exists>h. MonadErr.nrm (c2' a) (s,g) b (t,h))" for a s b t g
    using second[of a] unfolding Gequiv_def by blast
  have error_second: "MonadErr.err (c2 a) s \<longleftrightarrow> MonadErr.err (c2' a) (s,g)" for a s g
    using second[of a] unfolding Gequiv_def by blast
  have normal: "MonadErr.nrm (MonadErr.bind c1 c2) s b t \<longleftrightarrow>
    (\<exists>h. MonadErr.nrm (MonadErr.bind c1' c2') (s,g) b (t,h))" for s b t g
  proof
    assume "MonadErr.nrm (MonadErr.bind c1 c2) s b t"
    then obtain a mid where A: "MonadErr.nrm c1 s a mid" and B: "MonadErr.nrm (c2 a) mid b t"
      unfolding bind_nrm_iff by blast
    obtain gm where A': "MonadErr.nrm c1' (s,g) a (mid,gm)" using normal_first[where s=s and a=a and t=mid and g=g] A by blast
    obtain h where B': "MonadErr.nrm (c2' a) (mid,gm) b (t,h)" using normal_second[where a=a and s=mid and b=b and t=t and g=gm] B by blast
    show "\<exists>h. MonadErr.nrm (MonadErr.bind c1' c2') (s,g) b (t,h)"
      unfolding bind_nrm_iff using A' B' by blast
  next
    assume "\<exists>h. MonadErr.nrm (MonadErr.bind c1' c2') (s,g) b (t,h)"
    then obtain h a mid gm where A': "MonadErr.nrm c1' (s,g) a (mid,gm)"
      and B': "MonadErr.nrm (c2' a) (mid,gm) b (t,h)" unfolding bind_nrm_iff by auto
    have A: "MonadErr.nrm c1 s a mid" using normal_first[where s=s and a=a and t=mid and g=g] A' by blast
    have B: "MonadErr.nrm (c2 a) mid b t" using normal_second[where a=a and s=mid and b=b and t=t and g=gm] B' by blast
    show "MonadErr.nrm (MonadErr.bind c1 c2) s b t" unfolding bind_nrm_iff using A B by blast
  qed
  have error: "MonadErr.err (MonadErr.bind c1 c2) s \<longleftrightarrow> MonadErr.err (MonadErr.bind c1' c2') (s,g)" for s g
  proof -
    have next_error: "(\<exists>a mid. MonadErr.nrm c1 s a mid \<and> MonadErr.err (c2 a) mid) \<longleftrightarrow>
      (\<exists>a mid gm. MonadErr.nrm c1' (s,g) a (mid,gm) \<and> MonadErr.err (c2' a) (mid,gm))"
    proof
      assume "\<exists>a mid. MonadErr.nrm c1 s a mid \<and> MonadErr.err (c2 a) mid"
      then obtain a mid where A: "MonadErr.nrm c1 s a mid" and B: "MonadErr.err (c2 a) mid" by blast
      obtain gm where A': "MonadErr.nrm c1' (s,g) a (mid,gm)" using A normal_first[where s=s and a=a and t=mid and g=g] by blast
      have B': "MonadErr.err (c2' a) (mid,gm)" using B error_second[where a=a and s=mid and g=gm] by blast
      show "\<exists>a mid gm. MonadErr.nrm c1' (s,g) a (mid,gm) \<and> MonadErr.err (c2' a) (mid,gm)" using A' B' by blast
    next
      assume "\<exists>a mid gm. MonadErr.nrm c1' (s,g) a (mid,gm) \<and> MonadErr.err (c2' a) (mid,gm)"
      then obtain a mid gm where A': "MonadErr.nrm c1' (s,g) a (mid,gm)" and B': "MonadErr.err (c2' a) (mid,gm)" by blast
      have A: "MonadErr.nrm c1 s a mid" using normal_first[where s=s and a=a and t=mid and g=g] A' by blast
      have B: "MonadErr.err (c2 a) mid" using error_second[where a=a and s=mid and g=gm] B' by blast
      show "\<exists>a mid. MonadErr.nrm c1 s a mid \<and> MonadErr.err (c2 a) mid" using A B by blast
    qed
    show ?thesis unfolding bind_err_iff using next_error error_first[where s=s and g=g] by auto
  qed
  show ?thesis unfolding Gequiv_def using normal error by blast
qed

lemma Gequiv_choice:
  "Gequiv c1 c1' \<Longrightarrow> Gequiv c2 c2' \<Longrightarrow> Gequiv (choice c1 c2) (choice c1' c2')"
  unfolding Gequiv_def choice_def by (auto; blast)

lemma Gequiv_Gupdate:
  "Gupdate_live f \<Longrightarrow> Gequiv (MonadErr.ret ()) (Gupdate f)"
  unfolding Gequiv_def Gupdate_live_def Gupdate_def MonadErr.ret_def by auto

lemma Gequiv_Gupdate_l:
  assumes live: "Gupdate_live f" and eq: "Gequiv c c'"
  shows "Gequiv c (MonadErr.bind (Gupdate f) (\<lambda>_. c'))"
proof -
  have "Gequiv (MonadErr.bind (MonadErr.ret ()) (\<lambda>_. c))
    (MonadErr.bind (Gupdate f) (\<lambda>_. c'))"
    by (rule Gequiv_bind[OF Gequiv_Gupdate[OF live] eq])
  then show ?thesis by (simp add: bind_ret_l[unfolded program_equiv_is_record_equality])
qed

lemma Gequiv_Gupdate_r:
  assumes live: "Gupdate_live f" and eq: "Gequiv c c'"
  shows "Gequiv c (MonadErr.bind c' (\<lambda>_. Gupdate f))"
proof -
  have "Gequiv (MonadErr.bind c (\<lambda>x::unit. MonadErr.ret x))
    (MonadErr.bind c' (\<lambda>_. Gupdate f))"
    by (rule Gequiv_bind[OF eq]) (simp add: Gequiv_Gupdate[OF live])
  then show ?thesis by (simp add: bind_ret_r[unfolded program_equiv_is_record_equality])
qed

lemma Gequiv_fix':
  assumes step: "\<And>W W'. Gequiv W W' \<Longrightarrow> Gequiv (f W) (f' W')"
  shows "Gequiv (OmegaFix_Operations.BW_fix oLub_program bot_program f)
    (OmegaFix_Operations.BW_fix oLub_program bot_program f')"
proof -
  have finite: "Gequiv ((f ^^ n) ProgramPO.bot) ((f' ^^ n) ProgramPO.bot)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Gequiv_def ProgramPO.bot_def)
  next
    case (Suc n) show ?case unfolding funpow.simps comp_apply by (rule step[OF Suc.IH])
  qed
  have "Gequiv (program_Rec f) (program_Rec f')"
    using finite unfolding Gequiv_def program_Rec_nrm program_Rec_err by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

lemma Gequiv_assume: "Gequiv (test P) (test (\<lambda>(s,_). P s))"
  unfolding Gequiv_def test_def by auto

lemma Gequiv_whileP:
  assumes "Gequiv c c'"
  shows "Gequiv (whileP P c) (whileP (\<lambda>(s,_). P s) c')"
  unfolding whileP_def OmegaFix_Operations.Rec_def
  apply (rule Gequiv_fix')
  unfolding whileP_f_def
  apply (rule Gequiv_choice)
   apply (rule Gequiv_bind[OF Gequiv_assume])
   apply (rule Gequiv_bind[OF assms])
   apply assumption
  apply (rule Gequiv_bind)
   apply (simp add: Gequiv_def test_def split: prod.splits)
  apply (rule Gequiv_ret)
  done

lemma Hoare_toG:
  "Gequiv c c' \<Longrightarrow> Hoare P c Q \<Longrightarrow>
    (\<And>s g. P' (s,g) \<Longrightarrow> P s) \<Longrightarrow>
    Hoare P' c' (\<lambda>a (s,_). Q a s)"
  unfolding Gequiv_def Hoare_def by (auto split: prod.splits; blast)

lemma Hoare_fromG:
  "Gequiv c c' \<Longrightarrow> (\<And>s. P s \<Longrightarrow> \<exists>g. P' (s,g)) \<Longrightarrow>
    Hoare P' c' (\<lambda>a (s,_). Q a s) \<Longrightarrow> Hoare P c Q"
  unfolding Gequiv_def Hoare_def by (auto; metis)

lemma Hoare_nrm_fromG:
  "Gequiv c c' \<Longrightarrow> (\<And>s. P s \<Longrightarrow> \<exists>g. P' (s,g)) \<Longrightarrow>
    Hoare_nrm P' c' (\<lambda>a (s,_). Q a s) \<Longrightarrow> Hoare_nrm P c Q"
  unfolding Gequiv_def Hoare_nrm_def by (auto; metis)

lemma Hoare_liftG:
  "(\<And>g. Hoare (P g) c (Q g)) \<Longrightarrow>
    Hoare (\<lambda>(s,g). P g s) (liftG c) (\<lambda>a (s,g). Q g a s)"
  unfolding Hoare_def liftG_def by (auto split: prod.splits)

lemma Hoare_nrm_liftG':
  "(\<And>g. Hoare_nrm (\<lambda>s. P (s,g)) c (\<lambda>a s. Q a (s,g))) \<Longrightarrow>
    Hoare_nrm P (liftG c) Q"
  unfolding Hoare_nrm_def liftG_def by (auto split: prod.splits)

lemma Hoare_liftG':
  "(\<And>g. Hoare (\<lambda>s. P (s,g)) c (\<lambda>a s. Q a (s,g))) \<Longrightarrow> Hoare P (liftG c) Q"
  unfolding Hoare_def liftG_def by (auto split: prod.splits)

definition keepG :: "('g\<Rightarrow>bool) \<Rightarrow> ('s,'g,'a) programG \<Rightarrow> bool" where
  "keepG P c \<longleftrightarrow> Hoare (\<lambda>(_,g). P g) c (\<lambda>_ (_,g). P g)"

bundle ghost_err_syntax
begin
notation liftG ("\<up>\<^sub>e _" [1000] 999)
end

end
