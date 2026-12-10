theory MonadErrLoop
  imports "./MonadErrBasic"
begin

unbundle proper_relation_syntax


named_theorems error_rec_left
named_theorems error_rec_right

named_theorems error_mc_id
named_theorems error_mc_pointwise
named_theorems error_mc_bind
named_theorems error_mc_choice
named_theorems error_mc_rec
named_theorems error_mc_fix
named_theorems error_mc_const
named_theorems error_mc_at

definition oLub_program :: "('s,'a) program OmegaLub" where
  "oLub_program = \<lparr>omega_lub = ProgramPO.indexed_union\<rparr>"

definition bot_program :: "('s,'a) program Bot" where
  "bot_program = \<lparr>BourbakiWitt.Bot.bot = ProgramPO.bot\<rparr>"

interpretation oCPO_program: CompletePartialOrder_Setoid program_order program_equiv oLub_program bot_program
  apply unfold_locales
  apply (auto simp: program_order_def program_equiv_def ProgramPO.order_def ProgramPO.equiv_def
    oLub_program_def bot_program_def ProgramPO.indexed_union_def ProgramPO.bot_def
    Order_Operations.seq_mono_def Order_Operations.seq_least_upper_bound_def Order_Operations.seq_upper_bound_def Order_Operations.least_element_def
    le_fun_def fun_eq_iff)
  done

lemmas oCPO_program = oCPO_program.CompletePartialOrder_Setoid_axioms

text \<open>Transparent expansions of the source FP function dictionaries.\<close>

definition function_order :: "'a Order \<Rightarrow> ('i \<Rightarrow> 'a) Order" where
  "function_order R = \<lparr>order_rel = (\<lambda>f g. \<forall>i. order_rel R (f i) (g i))\<rparr>"

definition function_equiv :: "'a Equiv \<Rightarrow> ('i \<Rightarrow> 'a) Equiv" where
  "function_equiv E = \<lparr>PartialOrder_Setoid.Equiv.equiv = (\<lambda>f g. \<forall>i. PartialOrder_Setoid.Equiv.equiv E (f i) (g i))\<rparr>"

definition function_olub :: "'a OmegaLub \<Rightarrow> ('i \<Rightarrow> 'a) OmegaLub" where
  "function_olub olub_dict = \<lparr>omega_lub = (\<lambda>T i. omega_lub olub_dict (\<lambda>n. T n i))\<rparr>"

definition function_bot :: "'a Bot \<Rightarrow> ('i \<Rightarrow> 'a) Bot" where
  "function_bot B = \<lparr>BourbakiWitt.Bot.bot = (\<lambda>_. BourbakiWitt.Bot.bot B)\<rparr>"

lemma Transitive_lift:
  "transp (order_rel RB) \<Longrightarrow> transp (order_rel (function_order RB))"
  by (auto simp: function_order_def transp_def; blast)

lemma Reflexive_lift:
  "reflp (order_rel RB) \<Longrightarrow> reflp (order_rel (function_order RB))"
  by (simp add: function_order_def reflp_def)

locale MonadErr_Order_Operations = Order_Operations RA
  for RA :: "'a Order"
begin

definition increasing :: "(nat \<Rightarrow> 'a) \<Rightarrow> bool" where
  "increasing T \<longleftrightarrow> seq_mono T"

end


locale MonadErr_Mono_Operations =
  source_order: Order_Operations RA + target_order: Order_Operations RB
  for RA :: "'a Order" and RB :: "'b Order"
begin

definition mono :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "mono f \<longleftrightarrow> Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RB)) f"

end


locale MonadErr_Continuous_Operations =
  SeqContinuous_Operations RA OA EB OB
  for RA :: "'a Order" and OA :: "'a OmegaLub"
    and EB :: "'b Equiv" and OB :: "'b OmegaLub"
begin

definition continuous :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "continuous f \<longleftrightarrow> SeqContinuous_Operations.seq_continuous RA OA EB OB f"

end


locale MonadErr_MonoCont_Operations =
  MonadErr_Mono_Operations RA RB + MonadErr_Continuous_Operations RA OA EB OB
  for RA :: "'a Order" and OA :: "'a OmegaLub"
    and RB :: "'b Order" and EB :: "'b Equiv" and OB :: "'b OmegaLub"
begin

definition mono_cont :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "mono_cont f \<longleftrightarrow>
    MonadErr_Mono_Operations.mono RA RB f \<and>
    MonadErr_Continuous_Operations.continuous RA OA EB OB f"

end

locale monad_cpo = CompletePartialOrder_Setoid RA EA OA BA +
  MonadErr_Order_Operations RA + MonadErr_MonoCont_Operations RA OA RA EA OA
  for RA :: "'a Order" and EA :: "'a Equiv" and OA :: "'a OmegaLub" and BA :: "'a Bot" +
  assumes eqv: "equivp (PartialOrder_Setoid.Equiv.equiv EA)"
begin


lemma reflexivity: "order_rel RA x x"
  by (rule PO_Reflexive_Setoid; rule equivp_reflp[OF eqv])

lemma sequence_le:
  assumes "seq_mono T" "n \<le> m"
  shows "order_rel RA (T n) (T m)"
  by (rule seq_mono_nat_le[OF eqv assms(1) assms(2)])

lemma lub_upper:
  assumes inc: "seq_mono T"
  shows "order_rel RA (T n) (omega_lub OA T)"
  using CPO_SeqCont[OF inc] by (auto simp: Order_Operations.seq_least_upper_bound_def Order_Operations.seq_upper_bound_def)

lemma lub_least:
  assumes inc: "seq_mono T" and upper: "\<And>n. order_rel RA (T n) b"
  shows "order_rel RA (omega_lub OA T) b"
  using CPO_SeqCont[OF inc] upper by (auto simp: Order_Operations.seq_least_upper_bound_def Order_Operations.seq_upper_bound_def)

lemma bottom_le: "order_rel RA (BourbakiWitt.Bot.bot BA) x"
  using CPO_least by (simp add: Order_Operations.least_element_def)

lemma equiv_order_iff:
  "PartialOrder_Setoid.Equiv.equiv EA x y \<longleftrightarrow> order_rel RA x y \<and> order_rel RA y x"
proof
  assume e: "PartialOrder_Setoid.Equiv.equiv EA x y"
  have r: "PartialOrder_Setoid.Equiv.equiv EA y x" by (rule equivp_symp[OF eqv e])
  show "order_rel RA x y \<and> order_rel RA y x"
    using PO_Reflexive_Setoid[OF e] PO_Reflexive_Setoid[OF r] by blast
next
  assume "order_rel RA x y \<and> order_rel RA y x"
  then show "PartialOrder_Setoid.Equiv.equiv EA x y" by (auto intro: antisymmetricity_setoid)
qed

lemma iter_increasing:
  assumes fm: "mono F"
  shows "seq_mono (\<lambda>n. (F ^^ n) (BourbakiWitt.Bot.bot BA))"
  by (rule iter_bot_mono[proper_rule_full, OF eqv]) (use fm in \<open>auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def]\<close>)

lemma BW_fixpoint':
  "mono_cont f \<Longrightarrow>
   PartialOrder_Setoid.Equiv.equiv EA (BW_fix f) (f (BW_fix f))"
  apply (rule BourbakiWitt_fixpoint[proper_rule_full])
  using eqv by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] MonadErr_Continuous_Operations.continuous_def)

lemma function_cpo:
  "CompletePartialOrder_Setoid (function_order RA :: ('i \<Rightarrow> 'a) Order)
    (function_equiv EA) (function_olub OA) (function_bot BA)"
proof unfold_locales
  fix x y :: "'i \<Rightarrow> 'a"
  assume xy: "order_rel (function_order RA) x y"
    and yx: "order_rel (function_order RA) y x"
  show "PartialOrder_Setoid.Equiv.equiv (function_equiv EA) x y"
    using xy yx by (auto simp: function_order_def function_equiv_def intro: antisymmetricity_setoid)
next
  fix x y :: "'i \<Rightarrow> 'a"
  assume "PartialOrder_Setoid.Equiv.equiv (function_equiv EA) x y"
  then show "order_rel (function_order RA) x y"
    by (auto simp: function_order_def function_equiv_def intro: PO_Reflexive_Setoid)
next
  fix x y z :: "'i \<Rightarrow> 'a"
  assume "order_rel (function_order RA) x y" "order_rel (function_order RA) y z"
  then show "order_rel (function_order RA) x z"
    by (auto simp: function_order_def intro: PO_Transitive)
next
  fix T :: "nat \<Rightarrow> 'i \<Rightarrow> 'a"
  assume inc: "Order_Operations.seq_mono (function_order RA) T"
  have inc_i: "seq_mono (\<lambda>n. T n i)" for i
    using inc by (simp add: Order_Operations.seq_mono_def function_order_def)
  have upper: "order_rel RA (T n i) (omega_lub OA (\<lambda>n. T n i))" for n i
    by (rule lub_upper[OF inc_i])
  have least: "order_rel RA (omega_lub OA (\<lambda>n. T n i)) (b i)"
    if "\<And>n. order_rel RA (T n i) (b i)" for b i
    by (rule lub_least[OF inc_i that])
  show "Order_Operations.seq_least_upper_bound (function_order RA) T (omega_lub (function_olub OA) T)"
    using upper least
    by (auto simp: Order_Operations.seq_least_upper_bound_def Order_Operations.seq_upper_bound_def function_order_def function_olub_def)
next
  show "Order_Operations.least_element (function_order RA :: ('i \<Rightarrow> 'a) Order) (BourbakiWitt.Bot.bot (function_bot BA))"
    using bottom_le by (simp add: Order_Operations.least_element_def function_order_def function_bot_def)
qed

lemma function_equivalence:
  "equivp (PartialOrder_Setoid.Equiv.equiv (function_equiv EA :: ('i \<Rightarrow> 'a) Equiv))"
proof (rule equivpI)
  show "reflp (PartialOrder_Setoid.Equiv.equiv (function_equiv EA :: ('i \<Rightarrow> 'a) Equiv))"
    by (simp add: reflp_def function_equiv_def equivp_reflp[OF eqv])
next
  show "symp (PartialOrder_Setoid.Equiv.equiv (function_equiv EA :: ('i \<Rightarrow> 'a) Equiv))"
    unfolding symp_def
  proof (intro allI impI)
    fix x y :: "'i \<Rightarrow> 'a"
    assume H: "PartialOrder_Setoid.Equiv.equiv (function_equiv EA) x y"
    show "PartialOrder_Setoid.Equiv.equiv (function_equiv EA) y x"
      using H by (auto simp: function_equiv_def intro: equivp_symp[OF eqv])
  qed
next
  show "transp (PartialOrder_Setoid.Equiv.equiv (function_equiv EA :: ('i \<Rightarrow> 'a) Equiv))"
    unfolding transp_def
  proof (intro allI impI)
    fix x y z :: "'i \<Rightarrow> 'a"
    assume H1: "PartialOrder_Setoid.Equiv.equiv (function_equiv EA) x y"
      and H2: "PartialOrder_Setoid.Equiv.equiv (function_equiv EA) y z"
    have e1: "PartialOrder_Setoid.Equiv.equiv EA (x i) (y i)" for i
      using H1 by (simp add: function_equiv_def)
    have e2: "PartialOrder_Setoid.Equiv.equiv EA (y i) (z i)" for i
      using H2 by (simp add: function_equiv_def)
    have "PartialOrder_Setoid.Equiv.equiv EA (x i) (z i)" for i
      by (rule equivp_transp[OF eqv e1 e2])
    then show "PartialOrder_Setoid.Equiv.equiv (function_equiv EA) x z"
      by (simp add: function_equiv_def)
  qed
qed

lemma function_model:
  "monad_cpo (function_order RA :: ('i \<Rightarrow> 'a) Order)
    (function_equiv EA) (function_olub OA) (function_bot BA)"
  unfolding monad_cpo_def monad_cpo_axioms_def
  using function_cpo function_equivalence by blast

end

interpretation program_model: monad_cpo program_order program_equiv oLub_program bot_program
  unfolding monad_cpo_def monad_cpo_axioms_def
  using oCPO_program.CompletePartialOrder_Setoid_axioms Equivalence_program by blast

lemma program_model_axioms:
  "monad_cpo program_order program_equiv oLub_program bot_program"
  by (rule program_model.monad_cpo_axioms)

lemma function_program_model_axioms:
  "monad_cpo (function_order program_order) (function_equiv program_equiv)
    (function_olub oLub_program) (function_bot bot_program)"
  by (rule program_model.function_model)

lemma increasing_program_plus:
  fixes c :: "nat \<Rightarrow> 'i \<Rightarrow> ('s,'b) program"
  assumes "MonadErr_Order_Operations.increasing (function_order program_order) c"
  shows "order_rel (function_order program_order) (c n) (c (n+m))"
  apply (rule monad_cpo.sequence_le[OF function_program_model_axioms])
  using assms by (auto simp: MonadErr_Order_Operations.increasing_def)

lemma increasing_program_le:
  fixes c :: "nat \<Rightarrow> 'i \<Rightarrow> ('s,'b) program"
  assumes "n \<le> m" "MonadErr_Order_Operations.increasing (function_order program_order) c"
  shows "order_rel (function_order program_order) (c n) (c m)"
  apply (rule monad_cpo.sequence_le[OF function_program_model_axioms])
  using assms by (auto simp: MonadErr_Order_Operations.increasing_def)

lemma increasing_program_plus':
  fixes c :: "nat \<Rightarrow> ('s,'b) program"
  assumes "MonadErr_Order_Operations.increasing program_order c"
  shows "order_rel program_order (c n) (c (n+m))"
  apply (rule program_model.sequence_le)
  using assms by (auto simp: MonadErr_Order_Operations.increasing_def)

lemma increasing_program_le':
  fixes c :: "nat \<Rightarrow> ('s,'b) program"
  assumes "n \<le> m" "MonadErr_Order_Operations.increasing program_order c"
  shows "order_rel program_order (c n) (c m)"
  apply (rule program_model.sequence_le)
  using assms by (auto simp: MonadErr_Order_Operations.increasing_def)

lemma mono_intro:
  "(\<And>i. MonadErr_Mono_Operations.mono RX RY (\<lambda>x. f x i)) \<Longrightarrow> MonadErr_Mono_Operations.mono RX (function_order RY) f"
  by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] function_order_def)

lemma mono_bind:
  "MonadErr_Mono_Operations.mono RX program_order c1 \<Longrightarrow> (\<And>d. MonadErr_Mono_Operations.mono RX program_order (\<lambda>x. c2 x d)) \<Longrightarrow>
   MonadErr_Mono_Operations.mono RX program_order (\<lambda>x. MonadErr.bind (c1 x) (c2 x))"
  unfolding MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] program_order_def
  by (auto intro: programbind_included_Proper[proper_rule_full])

lemma mono_bind':
  fixes c1 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
    and c2 :: "('s,'b) program \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  shows "MonadErr_Mono_Operations.mono program_order program_order c1 \<Longrightarrow>
    (\<And>d. MonadErr_Mono_Operations.mono program_order program_order (\<lambda>x. c2 x d)) \<Longrightarrow>
    MonadErr_Mono_Operations.mono program_order program_order (\<lambda>x. MonadErr.bind (c1 x) (c2 x))"
  by (rule mono_bind)

lemma mono_choice:
  "MonadErr_Mono_Operations.mono RX program_order c1 \<Longrightarrow> MonadErr_Mono_Operations.mono RX program_order c2 \<Longrightarrow>
    MonadErr_Mono_Operations.mono RX program_order (\<lambda>x. choice (c1 x) (c2 x))"
  unfolding MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] program_order_def ProgramPO.order_def choice_def le_fun_def le_bool_def
  by auto

lemma mono_choice':
  fixes c1 c2 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
  shows "MonadErr_Mono_Operations.mono program_order program_order c1 \<Longrightarrow> MonadErr_Mono_Operations.mono program_order program_order c2 \<Longrightarrow>
    MonadErr_Mono_Operations.mono program_order program_order (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule mono_choice)

lemma continuous_intro:
  "(\<And>i. MonadErr_Continuous_Operations.continuous RX LX EY LY (\<lambda>x. f x i)) \<Longrightarrow>
    MonadErr_Continuous_Operations.continuous RX LX (function_equiv EY) (function_olub LY) f"
  by (auto simp: MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def function_equiv_def function_olub_def)

context monad_cpo
begin
lemma continuous_const:
  "MonadErr_Continuous_Operations.continuous RX LX EA OA (\<lambda>_. y)"
proof -
  have inc: "seq_mono (\<lambda>n::nat. y)" by (simp add: Order_Operations.seq_mono_def reflexivity)
  have xy: "order_rel RA y (omega_lub OA (\<lambda>n::nat. y))"
    by (rule lub_upper[OF inc])
  have yx: "order_rel RA (omega_lub OA (\<lambda>n::nat. y)) y"
    by (rule lub_least[OF inc]; rule reflexivity)
  show ?thesis using xy yx by (simp add: MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def equiv_order_iff)
qed
end

lemma continuous_const':
  fixes c :: "('s,'c) program"
  shows "MonadErr_Continuous_Operations.continuous (program_order :: ('s,'b) program Order) oLub_program program_equiv oLub_program (\<lambda>_. c)"
  by (rule monad_cpo.continuous_const[OF program_model_axioms])


lemma diagonal_witness:
  assumes pm: "\<And>i j. i \<le> j \<Longrightarrow> P i \<Longrightarrow> P j"
    and qm: "\<And>i j. i \<le> j \<Longrightarrow> Q i \<Longrightarrow> Q j"
  shows "((\<exists>i::nat. P i) \<and> (\<exists>j::nat. Q j)) \<longleftrightarrow> (\<exists>n. P n \<and> Q n)"
proof
  assume "(\<exists>i. P i) \<and> (\<exists>j. Q j)"
  then obtain i j where pi: "P i" and qj: "Q j" by blast
  have "P (max i j)" by (rule pm[OF _ pi]) simp
  moreover have "Q (max i j)" by (rule qm[OF _ qj]) simp
  ultimately show "\<exists>n. P n \<and> Q n" by blast
next
  assume "\<exists>n. P n \<and> Q n"
  then show "(\<exists>i. P i) \<and> (\<exists>j. Q j)" by blast
qed

lemma bind_indexed_union:
  fixes c1 :: "nat \<Rightarrow> ('s,'d) program"
    and c2 :: "nat \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  assumes m1: "\<And>i j. i \<le> j \<Longrightarrow> ProgramPO.order (c1 i) (c1 j)"
    and m2: "\<And>d i j. i \<le> j \<Longrightarrow> ProgramPO.order (c2 i d) (c2 j d)"
  shows "ProgramPO.equiv
    (MonadErr.bind (ProgramPO.indexed_union c1) (\<lambda>d. ProgramPO.indexed_union (\<lambda>n. c2 n d)))
    (ProgramPO.indexed_union (\<lambda>n. MonadErr.bind (c1 n) (c2 n)))"
proof -
  have n1: "MonadErr.nrm (c1 j) st d mid" if "i \<le> j" "MonadErr.nrm (c1 i) st d mid" for i j st d mid
    using m1[OF that(1)] that(2) unfolding ProgramPO.order_def le_fun_def le_bool_def by blast
  have n2: "MonadErr.nrm (c2 j d) mid b en" if "i \<le> j" "MonadErr.nrm (c2 i d) mid b en" for i j d mid b en
    using m2[OF that(1)] that(2) unfolding ProgramPO.order_def le_fun_def le_bool_def by blast
  have e2: "MonadErr.err (c2 j d) mid" if "i \<le> j" "MonadErr.err (c2 i d) mid" for i j d mid
    using m2[OF that(1)] that(2) unfolding ProgramPO.order_def le_fun_def le_bool_def by blast
  have normal_diag:
    "((\<exists>i. MonadErr.nrm (c1 i) st d mid) \<and> (\<exists>j. MonadErr.nrm (c2 j d) mid b en)) \<longleftrightarrow>
      (\<exists>n. MonadErr.nrm (c1 n) st d mid \<and> MonadErr.nrm (c2 n d) mid b en)" for st d mid b en
    by (rule diagonal_witness; erule n1 n2; assumption)
  have error_diag:
    "((\<exists>i. MonadErr.nrm (c1 i) st d mid) \<and> (\<exists>j. MonadErr.err (c2 j d) mid)) \<longleftrightarrow>
      (\<exists>n. MonadErr.nrm (c1 n) st d mid \<and> MonadErr.err (c2 n d) mid)" for st d mid
    by (rule diagonal_witness; erule n1 e2; assumption)
  show ?thesis
    by (auto simp: ProgramPO.equiv_def MonadErr.bind_def ProgramPO.indexed_union_def
      MonadErr.nrm_nrm_def MonadErr.nrm_err_def fun_eq_iff normal_diag error_diag; blast)
qed

context monad_cpo
begin
lemma continuous_bind:
  fixes c1 :: "'a \<Rightarrow> ('s,'d) program"
    and c2 :: "'a \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  assumes m1: "MonadErr_Mono_Operations.mono RA program_order c1"
    and c1: "MonadErr_Continuous_Operations.continuous RA OA program_equiv oLub_program c1"
    and m2: "\<And>d. MonadErr_Mono_Operations.mono RA program_order (\<lambda>x. c2 x d)"
    and c2: "\<And>d. MonadErr_Continuous_Operations.continuous RA OA program_equiv oLub_program (\<lambda>x. c2 x d)"
  shows "MonadErr_Continuous_Operations.continuous RA OA program_equiv oLub_program (\<lambda>x. MonadErr.bind (c1 x) (c2 x))"
  unfolding MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def
proof (intro allI impI)
  fix T
  assume inc: "seq_mono T"
  have E1: "c1 (omega_lub OA T) = ProgramPO.indexed_union (\<lambda>n. c1 (T n))"
    using c1 inc by (simp add: MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def program_equiv_def oLub_program_def program_equiv_is_record_equality)
  have E2: "c2 (omega_lub OA T) d = ProgramPO.indexed_union (\<lambda>n. c2 (T n) d)" for d
    using c2[of d] inc by (simp add: MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def program_equiv_def oLub_program_def program_equiv_is_record_equality)
  have Tle: "order_rel RA (T i) (T j)" if "i \<le> j" for i j
    by (rule sequence_le[OF inc that])
  have M1: "ProgramPO.order (c1 (T i)) (c1 (T j))" if "i \<le> j" for i j
    using m1 Tle[OF that] by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] program_order_def)
  have M2: "ProgramPO.order (c2 (T i) d) (c2 (T j) d)" if "i \<le> j" for d i j
    using m2[of d] Tle[OF that] by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] program_order_def)
  show "PartialOrder_Setoid.Equiv.equiv program_equiv
      (MonadErr.bind (c1 (omega_lub OA T)) (c2 (omega_lub OA T)))
      (omega_lub oLub_program (\<lambda>n. MonadErr.bind (c1 (T n)) (c2 (T n))))"
    using bind_indexed_union[OF M1 M2]
    by (simp add: program_equiv_def oLub_program_def E1 E2[abs_def])
qed
end

lemma continuous_bind':
  fixes c1 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
    and c2 :: "('s,'b) program \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  assumes "MonadErr_Mono_Operations.mono program_order program_order c1"
    "MonadErr_Continuous_Operations.continuous program_order oLub_program program_equiv oLub_program c1"
    "\<And>d. MonadErr_Mono_Operations.mono program_order program_order (\<lambda>x. c2 x d)"
    "\<And>d. MonadErr_Continuous_Operations.continuous program_order oLub_program program_equiv oLub_program (\<lambda>x. c2 x d)"
  shows "MonadErr_Continuous_Operations.continuous program_order oLub_program program_equiv oLub_program (\<lambda>x. MonadErr.bind (c1 x) (c2 x))"
  by (rule monad_cpo.continuous_bind[OF program_model_axioms]; fact)

lemma continuous_choice:
  assumes c1: "MonadErr_Continuous_Operations.continuous RX LX program_equiv oLub_program c1"
    and c2: "MonadErr_Continuous_Operations.continuous RX LX program_equiv oLub_program c2"
  shows "MonadErr_Continuous_Operations.continuous RX LX program_equiv oLub_program (\<lambda>x. choice (c1 x) (c2 x))"
  unfolding MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def
proof (intro allI impI)
  fix T
  assume inc: "Order_Operations.seq_mono RX T"
  have E1: "c1 (omega_lub LX T) = ProgramPO.indexed_union (\<lambda>n. c1 (T n))"
    using c1 inc by (simp add: MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def program_equiv_def oLub_program_def program_equiv_is_record_equality)
  have E2: "c2 (omega_lub LX T) = ProgramPO.indexed_union (\<lambda>n. c2 (T n))"
    using c2 inc by (simp add: MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def program_equiv_def oLub_program_def program_equiv_is_record_equality)
  show "PartialOrder_Setoid.Equiv.equiv program_equiv (choice (c1 (omega_lub LX T)) (c2 (omega_lub LX T)))
      (omega_lub oLub_program (\<lambda>n. choice (c1 (T n)) (c2 (T n))))"
    by (auto simp: E1 E2 program_equiv_def oLub_program_def ProgramPO.equiv_def
      choice_def ProgramPO.indexed_union_def fun_eq_iff)
qed

lemma continuous_choice':
  fixes c1 c2 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
  shows "MonadErr_Continuous_Operations.continuous program_order oLub_program program_equiv oLub_program c1 \<Longrightarrow>
    MonadErr_Continuous_Operations.continuous program_order oLub_program program_equiv oLub_program c2 \<Longrightarrow>
    MonadErr_Continuous_Operations.continuous program_order oLub_program program_equiv oLub_program (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule continuous_choice)

lemma mono_cont_pointwise [error_mc_pointwise]:
  "(\<And>i. MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY (\<lambda>x. f x i)) \<Longrightarrow>
    MonadErr_MonoCont_Operations.mono_cont RX LX (function_order RY) (function_equiv EY) (function_olub LY) f"
  by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def
    function_order_def function_equiv_def function_olub_def)

lemma mono_cont_at [error_mc_at]:
  "MonadErr_MonoCont_Operations.mono_cont RX LX (function_order RY) (function_equiv EY) (function_olub LY) f \<Longrightarrow>
    MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY (\<lambda>x. f x i)"
  by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def
    function_order_def function_equiv_def function_olub_def)

context monad_cpo
begin
lemma mono_cont_id [error_mc_id]: "mono_cont (\<lambda>x. x)"
  using eqv by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def intro: equivp_reflp)
end

lemma mono_cont_intro:
  "(\<And>a. MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program)
    program_order program_equiv oLub_program (\<lambda>W. f W a)) \<Longrightarrow>
   MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program)
    (function_order program_order) (function_equiv program_equiv) (function_olub oLub_program) f"
  by (rule mono_cont_pointwise)

context monad_cpo
begin
lemma mono_cont_const [error_mc_const]: "MonadErr_MonoCont_Operations.mono_cont RX LX RA EA OA (\<lambda>_. y)"
  by (simp add: MonadErr_MonoCont_Operations.mono_cont_def MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] reflexivity continuous_const)
end

lemma mono_cont_const':
  fixes c :: "('s,'c) program"
  shows "MonadErr_MonoCont_Operations.mono_cont (program_order :: ('s,'b) program Order) oLub_program program_order program_equiv oLub_program (\<lambda>_. c)"
  by (rule monad_cpo.mono_cont_const[OF program_model_axioms])

context monad_cpo
begin
lemma mono_cont_bind [error_mc_bind]:
  "MonadErr_MonoCont_Operations.mono_cont RA OA program_order program_equiv oLub_program c1 \<Longrightarrow>
   (\<And>d. MonadErr_MonoCont_Operations.mono_cont RA OA program_order program_equiv oLub_program (\<lambda>x. c2 x d)) \<Longrightarrow>
   MonadErr_MonoCont_Operations.mono_cont RA OA program_order program_equiv oLub_program (\<lambda>x. MonadErr.bind (c1 x) (c2 x))"
  by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def intro: mono_bind continuous_bind)
end

lemma mono_cont_bind':
  fixes c1 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
    and c2 :: "('s,'b) program \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  shows "MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program c1 \<Longrightarrow>
    (\<And>d. MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program (\<lambda>x. c2 x d)) \<Longrightarrow>
    MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program (\<lambda>x. MonadErr.bind (c1 x) (c2 x))"
  by (rule monad_cpo.mono_cont_bind[OF program_model_axioms])

context monad_cpo
begin
lemma mono_cont_choice [error_mc_choice]:
  "MonadErr_MonoCont_Operations.mono_cont RA OA program_order program_equiv oLub_program c1 \<Longrightarrow>
   MonadErr_MonoCont_Operations.mono_cont RA OA program_order program_equiv oLub_program c2 \<Longrightarrow>
   MonadErr_MonoCont_Operations.mono_cont RA OA program_order program_equiv oLub_program (\<lambda>x. choice (c1 x) (c2 x))"
  by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def intro: mono_choice continuous_choice)
end

lemma increasing_mono_increasing:
  "MonadErr_Order_Operations.increasing RA T \<Longrightarrow> MonadErr_Mono_Operations.mono RA RB f \<Longrightarrow> MonadErr_Order_Operations.increasing RB (\<lambda>n. f (T n))"
  by (auto simp: MonadErr_Order_Operations.increasing_def Order_Operations.seq_mono_def MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])


context monad_cpo
begin

lemma mono_BW_fix:
  assumes fm: "\<And>a. mono (f a)"
    and am: "\<And>b. MonadErr_Mono_Operations.mono RX RA (\<lambda>a. f a b)"
  shows "MonadErr_Mono_Operations.mono RX RA (\<lambda>a. BW_fix (f a))"
  unfolding MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def]
proof (intro allI impI)
  fix a a'
  assume aa: "order_rel RX a a'"
  show "order_rel RA (BW_fix (f a)) (BW_fix (f a'))"
  proof (rule BourbakiWitt_fixpoint_monotonic[proper_rule_full, OF eqv])
    show "order_rel RA x y \<Longrightarrow> order_rel RA (f a x) (f a y)" for x y
      using fm[of a] by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])
    show "order_rel RA x y \<Longrightarrow> order_rel RA (f a' x) (f a' y)" for x y
      using fm[of a'] by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])
    fix x y
    assume xy: "order_rel RA x y"
    have one: "order_rel RA (f a x) (f a y)" using fm[of a] xy by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])
    have two: "order_rel RA (f a y) (f a' y)" using am[of y] aa by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])
    show "order_rel RA (f a x) (f a' y)" by (rule PO_Transitive[OF one two])
  qed
qed
end

locale monad_cpo_pair = A: monad_cpo RA EA OA BA + B: monad_cpo RB EB OB BB
  for RA EA OA BA RB EB OB BB
begin

interpretation Pair_Mono: MonadErr_Mono_Operations RA RB .
interpretation Pair_Continuous: MonadErr_Continuous_Operations RA OA EB OB .

lemma BW_fix_seq_cont_general:
  assumes fm: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r ((order_rel RB) \<Rightarrow>\<^sub>r (order_rel RB))) f"
    and fc: "\<And>a. MonadErr_Continuous_Operations.continuous RB OB EB OB (f a)"
    and ac: "\<And>b. Pair_Continuous.continuous (\<lambda>a. f a b)"
  shows "Pair_Continuous.continuous (\<lambda>a. B.BW_fix (f a))"
proof -
  note fm = fm[proper_rule_full]
  have fmono: "MonadErr_Mono_Operations.mono RB RB (f a)" for a
    using fm A.reflexivity by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])
  have amono: "Pair_Mono.mono (\<lambda>a. f a b)" for b
    using fm B.reflexivity by (auto simp: MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])
  have lm: "order_rel RB (B.BW_fix (f a)) (B.BW_fix (f a'))"
    if "order_rel RA a a'" for a a'
    using B.mono_BW_fix[OF fmono amono] that unfolding MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def] by blast
  have fixeq: "PartialOrder_Setoid.Equiv.equiv EB (B.BW_fix (f a)) (f a (B.BW_fix (f a)))" for a
    by (rule B.BW_fixpoint') (simp add: MonadErr_MonoCont_Operations.mono_cont_def fmono fc)
  show ?thesis unfolding MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def
  proof (intro allI impI)
    fix T
    assume inc: "A.seq_mono T"
    have Tle: "order_rel RA (T n) (T m)" if "n \<le> m" for n m
      by (rule A.sequence_le[OF inc that])
    let ?L = "\<lambda>n. B.BW_fix (f (T n))"
    let ?V = "omega_lub OB ?L"
    have incL: "B.seq_mono ?L"
      unfolding Order_Operations.seq_mono_def by (intro allI; rule lm; rule Tle; simp)
    have expandA: "PartialOrder_Setoid.Equiv.equiv EB (f (omega_lub OA T) ?V) (omega_lub OB (\<lambda>n. f (T n) ?V))"
      using ac[of ?V] inc by (auto simp: MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def)
    have expandB: "PartialOrder_Setoid.Equiv.equiv EB (f (T n) ?V) (omega_lub OB (\<lambda>m. f (T n) (?L m)))" for n
      using fc[of "T n"] incL by (auto simp: MonadErr_Continuous_Operations.continuous_def SeqContinuous_Operations.seq_continuous_def)
    have outermono: "B.seq_mono (\<lambda>n. f (T n) ?V)"
      unfolding Order_Operations.seq_mono_def
      by (intro allI; rule fm[OF Tle B.reflexivity]; simp)
    have innermono: "B.seq_mono (\<lambda>m. f (T n) (?L m))" for n
      unfolding Order_Operations.seq_mono_def
      by (intro allI; rule fm[OF A.reflexivity lm[OF Tle]]; simp)
    have cells: "order_rel RB (f (T n) (?L m)) ?V" for n m
    proof -
      let ?k = "max n m"
      have step: "order_rel RB (f (T n) (?L m)) (f (T ?k) (?L ?k))"
        by (rule fm[OF Tle lm[OF Tle]]) simp_all
      have fixed: "order_rel RB (f (T ?k) (?L ?k)) (?L ?k)"
        using fixeq[of "T ?k"] by (simp add: B.equiv_order_iff)
      have near: "order_rel RB (f (T n) (?L m)) (?L ?k)" by (rule B.PO_Transitive[OF step fixed])
      show ?thesis by (rule B.PO_Transitive[OF near B.lub_upper[OF incL]])
    qed
    have rows: "order_rel RB (f (T n) ?V) ?V" for n
    proof -
      have eqle: "order_rel RB (f (T n) ?V) (omega_lub OB (\<lambda>m. f (T n) (?L m)))"
        using expandB[of n] by (simp add: B.equiv_order_iff)
      have upper: "order_rel RB (omega_lub OB (\<lambda>m. f (T n) (?L m))) ?V"
        by (rule B.lub_least[OF innermono]; rule cells)
      show ?thesis by (rule B.PO_Transitive[OF eqle upper])
    qed
    have closed: "order_rel RB (f (omega_lub OA T) ?V) ?V"
    proof -
      have eqle: "order_rel RB (f (omega_lub OA T) ?V) (omega_lub OB (\<lambda>n. f (T n) ?V))"
        using expandA by (simp add: B.equiv_order_iff)
      have upper: "order_rel RB (omega_lub OB (\<lambda>n. f (T n) ?V)) ?V"
        by (rule B.lub_least[OF outermono]; rule rows)
      show ?thesis by (rule B.PO_Transitive[OF eqle upper])
    qed
    have finite: "order_rel RB ((f (omega_lub OA T) ^^ n) (BourbakiWitt.Bot.bot BB)) ?V" for n
    proof (induction n)
      case 0 show ?case by (simp add: B.bottom_le)
    next
      case (Suc n)
      have step: "order_rel RB (f (omega_lub OA T) ((f (omega_lub OA T) ^^ n) (BourbakiWitt.Bot.bot BB)))
        (f (omega_lub OA T) ?V)"
        by (rule fm[OF A.reflexivity Suc.IH])
      show ?case using B.PO_Transitive[OF step closed] by simp
    qed
    have left: "order_rel RB (B.BW_fix (f (omega_lub OA T))) ?V"
      by (subst OmegaFix_Operations.BW_fix_def; rule B.lub_least[OF B.iter_increasing[OF fmono]]; rule finite)
    have right: "order_rel RB ?V (B.BW_fix (f (omega_lub OA T)))"
      by (rule B.lub_least[OF incL]; rule lm; rule A.lub_upper[OF inc])
    show "PartialOrder_Setoid.Equiv.equiv EB (B.BW_fix (f (omega_lub OA T))) ?V"
      using left right by (simp add: B.equiv_order_iff)
  qed
qed

lemma mono_cont_BW_fix [error_mc_fix]:
  assumes fa: "\<And>a. MonadErr_MonoCont_Operations.mono_cont RB OB RB EB OB (f a)"
    and fb: "\<And>b. MonadErr_MonoCont_Operations.mono_cont RA OA RB EB OB (\<lambda>a. f a b)"
  shows "MonadErr_MonoCont_Operations.mono_cont RA OA RB EB OB (\<lambda>a. B.BW_fix (f a))"
proof -
  have joint: "order_rel RB (f a b) (f a' b')" if "order_rel RA a a'" "order_rel RB b b'" for a a' b b'
  proof -
    have one: "order_rel RB (f a b) (f a b')" using fa[of a] that(2) by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])
    have two: "order_rel RB (f a b') (f a' b')" using fb[of b'] that(1) by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def])
    show ?thesis by (rule B.PO_Transitive[OF one two])
  qed
  show ?thesis unfolding MonadErr_MonoCont_Operations.mono_cont_def
    apply (intro conjI)
     apply (rule B.mono_BW_fix)
    using fa fb apply (auto simp: MonadErr_MonoCont_Operations.mono_cont_def)[2]
    apply (rule BW_fix_seq_cont_general[proper_rule_full, OF joint])
    using fa fb by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def)
qed
end

lemma mono_cont_choice':
  fixes c1 c2 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
  shows "MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program c1 \<Longrightarrow>
    MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program c2 \<Longrightarrow>
    MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule monad_cpo.mono_cont_choice[OF program_model_axioms])

context monad_cpo
begin

lemma Rec_unfold:
  "mono_cont f \<Longrightarrow>
   PartialOrder_Setoid.Equiv.equiv EA (OmegaFix_Operations.Rec OA BA f) (f (OmegaFix_Operations.Rec OA BA f))"
  unfolding OmegaFix_Operations.Rec_def by (rule BW_fixpoint')

lemma Rec_mono:
  "(\<And>a. mono (f a)) \<Longrightarrow> (\<And>b. MonadErr_Mono_Operations.mono RX RA (\<lambda>a. f a b)) \<Longrightarrow>
   MonadErr_Mono_Operations.mono RX RA (\<lambda>a. OmegaFix_Operations.Rec OA BA (f a))"
  unfolding OmegaFix_Operations.Rec_def by (rule mono_BW_fix)
end

context monad_cpo_pair
begin

interpretation Pair_Continuous: MonadErr_Continuous_Operations RA OA EB OB .
lemma Rec_continuous:
  "(\<And>a. MonadErr_MonoCont_Operations.mono_cont RB OB RB EB OB (f a)) \<Longrightarrow>
   (\<And>b. MonadErr_MonoCont_Operations.mono_cont RA OA RB EB OB (\<lambda>a. f a b)) \<Longrightarrow>
   Pair_Continuous.continuous (\<lambda>a. OmegaFix_Operations.Rec OB BB (f a))"
  unfolding OmegaFix_Operations.Rec_def using mono_cont_BW_fix by (auto simp: MonadErr_MonoCont_Operations.mono_cont_def)

lemma mono_cont_Rec [error_mc_rec]:
  "(\<And>a. MonadErr_MonoCont_Operations.mono_cont RB OB RB EB OB (f a)) \<Longrightarrow>
   (\<And>b. MonadErr_MonoCont_Operations.mono_cont RA OA RB EB OB (\<lambda>a. f a b)) \<Longrightarrow>
   MonadErr_MonoCont_Operations.mono_cont RA OA RB EB OB (\<lambda>a. OmegaFix_Operations.Rec OB BB (f a))"
  unfolding OmegaFix_Operations.Rec_def by (rule mono_cont_BW_fix)
end


abbreviation program_Rec :: "(('s,'a) program \<Rightarrow> ('s,'a) program) \<Rightarrow> ('s,'a) program" where
  "program_Rec F \<equiv> OmegaFix_Operations.Rec oLub_program bot_program F"

abbreviation function_Rec :: "(('i \<Rightarrow> ('s,'a) program) \<Rightarrow> 'i \<Rightarrow> ('s,'a) program)
  \<Rightarrow> 'i \<Rightarrow> ('s,'a) program" where
  "function_Rec F \<equiv> OmegaFix_Operations.Rec (function_olub oLub_program) (function_bot bot_program) F"

method_setup mono_cont_auto = \<open>
  Scan.succeed (Monad_Methods.mono_cont_method @{const_name MonadErr_MonoCont_Operations.mono_cont}
    [("bind", [@{const_name Monad.bind}, @{const_name MonadErr.bind}]),
     ("choice", [@{const_name choice}]), ("rec", [@{const_name OmegaFix_Operations.Rec}]),
     ("fix", [@{const_name OmegaFix_Operations.BW_fix}])]
    [("id", @{named_theorems error_mc_id}),
      ("pointwise", @{named_theorems error_mc_pointwise}),
      ("bind", @{named_theorems error_mc_bind}),
      ("choice", @{named_theorems error_mc_choice}),
      ("rec", @{named_theorems error_mc_rec}),
      ("fix", @{named_theorems error_mc_fix}),
      ("const", @{named_theorems error_mc_const}),
      ("at", @{named_theorems error_mc_at})])
\<close> "Source-shaped monotonicity and continuity proof search over active dictionaries"
method_setup unfold_rec = \<open>
  Scan.optional (Scan.lift (Args.$$$ "in" |-- Args.name) >> SOME) NONE >>
    Monad_Methods.rec_method [(@{const_name OmegaFix_Operations.Rec}, 3)]
      @{named_theorems error_rec_left} @{named_theorems error_rec_right}
      (Monad_Methods.mono_cont_method @{const_name MonadErr_MonoCont_Operations.mono_cont}
    [("bind", [@{const_name Monad.bind}, @{const_name MonadErr.bind}]),
     ("choice", [@{const_name choice}]), ("rec", [@{const_name OmegaFix_Operations.Rec}]),
     ("fix", [@{const_name OmegaFix_Operations.BW_fix}])]
    [("id", @{named_theorems error_mc_id}),
      ("pointwise", @{named_theorems error_mc_pointwise}),
      ("bind", @{named_theorems error_mc_bind}),
      ("choice", @{named_theorems error_mc_choice}),
      ("rec", @{named_theorems error_mc_rec}),
      ("fix", @{named_theorems error_mc_fix}),
      ("const", @{named_theorems error_mc_const}),
      ("at", @{named_theorems error_mc_at})])
\<close> "Unfold exactly a top-level OmegaFix_Operations.Rec side after proving its source continuity premise"
method_setup unfold_rec_in = \<open>
  Scan.lift Args.name >> (fn name =>
    Monad_Methods.rec_method [(@{const_name OmegaFix_Operations.Rec}, 3)]
      @{named_theorems error_rec_left} @{named_theorems error_rec_right}
      (Monad_Methods.mono_cont_method @{const_name MonadErr_MonoCont_Operations.mono_cont}
    [("bind", [@{const_name Monad.bind}, @{const_name MonadErr.bind}]),
     ("choice", [@{const_name choice}]), ("rec", [@{const_name OmegaFix_Operations.Rec}]),
     ("fix", [@{const_name OmegaFix_Operations.BW_fix}])]
    [("id", @{named_theorems error_mc_id}),
      ("pointwise", @{named_theorems error_mc_pointwise}),
      ("bind", @{named_theorems error_mc_bind}),
      ("choice", @{named_theorems error_mc_choice}),
      ("rec", @{named_theorems error_mc_rec}),
      ("fix", @{named_theorems error_mc_fix}),
      ("const", @{named_theorems error_mc_const}),
      ("at", @{named_theorems error_mc_at})]) (SOME name))
\<close> "Unfold a top-level OmegaFix_Operations.Rec side in the selected fact"

definition while_f :: "('s,bool) program \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program" where
  "while_f cond body W = MonadErr.bind cond
    (\<lambda>x. if x then MonadErr.bind body (\<lambda>_. W) else MonadErr.ret ())"

definition while where "while cond body = program_Rec (while_f cond body)"

definition whileP_f :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program" where
  "whileP_f cond body W = choice
    (MonadErr.bind (test cond) (\<lambda>_. MonadErr.bind body (\<lambda>_. W)))
    (MonadErr.bind (test (\<lambda>s. \<not> cond s)) (\<lambda>_. MonadErr.ret ()))"

definition whileP where "whileP cond body = program_Rec (whileP_f cond body)"

definition whileret_f :: "('a \<Rightarrow> ('s,bool) program) \<Rightarrow> ('a \<Rightarrow> ('s,'a) program)
  \<Rightarrow> ('a \<Rightarrow> ('s,'a) program) \<Rightarrow> 'a \<Rightarrow> ('s,'a) program" where
  "whileret_f cond body W = (\<lambda>a. MonadErr.bind (cond a)
    (\<lambda>x. if x then MonadErr.bind (body a) W else MonadErr.ret a))"

definition continue :: "'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program" where
  "continue a = MonadErr.ret (by_continue a)"

definition break :: "'b \<Rightarrow> ('s,('a,'b) CntOrBrk) program" where
  "break b = MonadErr.ret (by_break b)"

definition whileret where "whileret cond body = function_Rec (whileret_f cond body)"

definition whileretP_f :: "('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> ('s,'a) program)
  \<Rightarrow> ('a \<Rightarrow> ('s,'a) program) \<Rightarrow> 'a \<Rightarrow> ('s,'a) program" where
  "whileretP_f cond body W = (\<lambda>a. choice
    (MonadErr.bind (test (cond a)) (\<lambda>_. MonadErr.bind (body a) W))
    (MonadErr.bind (test (\<lambda>s. \<not> cond a s)) (\<lambda>_. MonadErr.ret a)))"

definition whileretP where "whileretP cond body = function_Rec (whileretP_f cond body)"

definition repeat_break_f :: "('a \<Rightarrow> ('s,('a,'b) CntOrBrk) program)
  \<Rightarrow> ('a \<Rightarrow> ('s,'b) program) \<Rightarrow> 'a \<Rightarrow> ('s,'b) program" where
  "repeat_break_f body W a = MonadErr.bind (body a)
    (\<lambda>x. case x of by_continue a' \<Rightarrow> W a' | by_break b \<Rightarrow> MonadErr.ret b)"

definition repeat_break where "repeat_break body = function_Rec (repeat_break_f body)"

definition repeat_break_f_noinput :: "('s,(unit,'b) CntOrBrk) program
  \<Rightarrow> ('s,'b) program \<Rightarrow> ('s,'b) program" where
  "repeat_break_f_noinput body W = MonadErr.bind body
    (\<lambda>x. case x of by_continue _ \<Rightarrow> W | by_break b \<Rightarrow> MonadErr.ret b)"

definition repeat_break_noin where "repeat_break_noin body = program_Rec (repeat_break_f_noinput body)"

definition range_iter_f :: "int \<Rightarrow> (int \<Rightarrow> 'a \<Rightarrow> ('s,'a) program)
  \<Rightarrow> (int \<times> 'a \<Rightarrow> ('s,'a) program) \<Rightarrow> int \<times> 'a \<Rightarrow> ('s,'a) program" where
  "range_iter_f hi body W = (\<lambda>(lo,a0). choice
    (MonadErr.bind (testPure (lo < hi)) (\<lambda>_. MonadErr.bind (body lo a0) (\<lambda>a1. W (lo+1,a1))))
    (MonadErr.bind (testPure (lo \<ge> hi)) (\<lambda>_. MonadErr.ret a0)))"

definition range_iter where "range_iter lo hi body = (\<lambda>a. function_Rec (range_iter_f hi body) (lo,a))"

definition range_iter_break_f :: "int \<Rightarrow> (int \<Rightarrow> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program)
  \<Rightarrow> (int \<times> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program)
  \<Rightarrow> int \<times> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program" where
  "range_iter_break_f hi body W = (\<lambda>(lo,a0). choice
    (MonadErr.bind (testPure (lo < hi)) (\<lambda>_. MonadErr.bind (body lo a0)
      (\<lambda>ab. case ab of by_continue a1 \<Rightarrow> W (lo+1,a1) | by_break b \<Rightarrow> break b)))
    (MonadErr.bind (testPure (lo \<ge> hi)) (\<lambda>_. continue a0)))"

definition range_iter_break where
  "range_iter_break lo hi body = (\<lambda>a. function_Rec (range_iter_break_f hi body) (lo,a))"

definition forset_f :: "('a \<Rightarrow> ('s,unit) program) \<Rightarrow>
  (('a \<Rightarrow> bool) \<Rightarrow> ('s,unit) program) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" where
  "forset_f body W universe = choice
    (MonadErr.bind (get (\<lambda>_ a. universe a)) (\<lambda>a.
      MonadErr.bind (body a) (\<lambda>_. W (\<lambda>x. universe x \<and> x \<noteq> a))))
    (MonadErr.bind (testPure (universe = (\<lambda>_. False))) (\<lambda>_. MonadErr.ret ()))"

definition forset where "forset universe body = function_Rec (forset_f body) universe"

definition Repeat_f :: "('s,unit) program \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program" where
  "Repeat_f body W = MonadErr.bind body (\<lambda>_. W)"

definition Repeat where "Repeat body = program_Rec (Repeat_f body)"

primrec list_iter :: "('a \<Rightarrow> 'b \<Rightarrow> ('s,'b) program) \<Rightarrow> 'a list \<Rightarrow> 'b \<Rightarrow> ('s,'b) program" where
  "list_iter body [] b = MonadErr.ret b"
| "list_iter body (a#xs) b = MonadErr.bind (body a b) (list_iter body xs)"

definition ret_some :: "'a option \<Rightarrow> ('s,bool) program" where
  "ret_some a = (case a of Some _ \<Rightarrow> MonadErr.ret True | None \<Rightarrow> MonadErr.ret False)"

text \<open>Concrete instances for loop proofs; public arbitrary-CPO rules remain above.\<close>

lemma program_function_at:
  "MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program)
    program_order program_equiv oLub_program (\<lambda>W. W a)"
  by (rule mono_cont_at[OF monad_cpo.mono_cont_id[OF function_program_model_axioms]])

lemma mc_if:
  "MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY f \<Longrightarrow> MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY g \<Longrightarrow>
   MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY (\<lambda>x. if P then f x else g x)"
  by (cases P) simp_all

lemma mc_CntOrBrk:
  "(\<And>a. MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY (\<lambda>x. f x a)) \<Longrightarrow>
   (\<And>b. MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY (\<lambda>x. g x b)) \<Longrightarrow>
   MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY (\<lambda>x. case r of by_continue a \<Rightarrow> f x a | by_break b \<Rightarrow> g x b)"
  by (cases r) simp_all

lemma mc_prod:
  "(\<And>a b. MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY (\<lambda>x. f x a b)) \<Longrightarrow>
   MonadErr_MonoCont_Operations.mono_cont RX LX RY EY LY (\<lambda>x. case p of (a,b) \<Rightarrow> f x a b)"
  by (cases p) simp_all

method error_cont_solver =
  (rule monad_cpo.mono_cont_const[OF program_model_axioms] |
   rule monad_cpo.mono_cont_id[OF program_model_axioms] |
   rule monad_cpo.mono_cont_id[OF function_program_model_axioms] |
   rule program_function_at |
   (rule monad_cpo.mono_cont_bind[OF program_model_axioms]; error_cont_solver) |
   (rule monad_cpo.mono_cont_bind[OF function_program_model_axioms]; error_cont_solver) |
   (rule monad_cpo.mono_cont_choice[OF program_model_axioms]; error_cont_solver) |
   (rule monad_cpo.mono_cont_choice[OF function_program_model_axioms]; error_cont_solver) |
   (rule mc_if; error_cont_solver) |
   (rule mc_CntOrBrk; error_cont_solver) |
   (rule mc_prod; error_cont_solver) |
   (rule mono_cont_pointwise; error_cont_solver))

lemma program_Rec_unfold:
  assumes "MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program F"
  shows "ProgramPO.equiv (program_Rec F) (F (program_Rec F))"
  using monad_cpo.Rec_unfold[OF program_model_axioms assms] by (simp add: program_equiv_def)

lemma function_Rec_unfold:
  assumes "MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program)
    (function_order program_order) (function_equiv program_equiv) (function_olub oLub_program) F"
  shows "\<forall>i. ProgramPO.equiv (function_Rec F i) (F (function_Rec F) i)"
  using monad_cpo.Rec_unfold[OF function_program_model_axioms assms]
  by (simp add: function_equiv_def program_equiv_def)

lemma while_unfold: "ProgramPO.equiv (while cond body) (while_f cond body (while cond body))"
proof -
  have cont: "MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program (while_f cond body)"
    unfolding while_f_def by error_cont_solver
  show ?thesis unfolding while_def by (rule program_Rec_unfold[OF cont])
qed

lemma whileP_unfold: "ProgramPO.equiv (whileP cond body) (whileP_f cond body (whileP cond body))"
proof -
  have cont: "MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program (whileP_f cond body)"
    unfolding whileP_f_def by error_cont_solver
  show ?thesis unfolding whileP_def by (rule program_Rec_unfold[OF cont])
qed

lemma whileret_unfold: "\<forall>a. ProgramPO.equiv (whileret cond body a) (whileret_f cond body (whileret cond body) a)"
proof -
  have cont: "MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program) (function_order program_order) (function_equiv program_equiv) (function_olub oLub_program) (whileret_f cond body)"
    unfolding whileret_f_def by error_cont_solver
  show ?thesis unfolding whileret_def by (rule function_Rec_unfold[OF cont])
qed

lemma repeat_break_unfold: "\<forall>a. ProgramPO.equiv (repeat_break body a) (repeat_break_f body (repeat_break body) a)"
proof -
  have cont: "MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program) (function_order program_order) (function_equiv program_equiv) (function_olub oLub_program) (repeat_break_f body)"
    unfolding repeat_break_f_def by error_cont_solver
  show ?thesis unfolding repeat_break_def by (rule function_Rec_unfold[OF cont])
qed

lemma repeat_break_noin_unfold: "ProgramPO.equiv (repeat_break_noin body) (repeat_break_f_noinput body (repeat_break_noin body))"
proof -
  have cont: "MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program (repeat_break_f_noinput body)"
    unfolding repeat_break_f_noinput_def by error_cont_solver
  show ?thesis unfolding repeat_break_noin_def by (rule program_Rec_unfold[OF cont])
qed

lemma range_iter_unfold_aux:
  "\<forall>ia. ProgramPO.equiv ((\<lambda>(lo,a). range_iter lo hi body a) ia)
    (range_iter_f hi body (\<lambda>(lo,a). range_iter lo hi body a) ia)"
proof -
  have cont: "MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program)
    (function_order program_order) (function_equiv program_equiv) (function_olub oLub_program) (range_iter_f hi body)"
    unfolding range_iter_f_def by error_cont_solver
  show ?thesis unfolding range_iter_def
    by (simp only: case_prod_eta; rule function_Rec_unfold[OF cont])
qed

lemma range_iter_unfold:
  "ProgramPO.equiv (range_iter lo hi body a) (choice
    (MonadErr.bind (testPure (lo < hi)) (\<lambda>_. MonadErr.bind (body lo a) (\<lambda>b. range_iter (lo+1) hi body b)))
    (MonadErr.bind (testPure (lo \<ge> hi)) (\<lambda>_. MonadErr.ret a)))"
  using spec[OF range_iter_unfold_aux[of hi body], of "(lo,a)"] by (simp add: range_iter_f_def)

lemma range_iter_break_unfold_aux:
  "\<forall>ia. ProgramPO.equiv ((\<lambda>(lo,a). range_iter_break lo hi body a) ia)
    (range_iter_break_f hi body (\<lambda>(lo,a). range_iter_break lo hi body a) ia)"
proof -
  have cont: "MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program)
    (function_order program_order) (function_equiv program_equiv) (function_olub oLub_program) (range_iter_break_f hi body)"
    unfolding range_iter_break_f_def by error_cont_solver
  show ?thesis unfolding range_iter_break_def
    by (simp only: case_prod_eta; rule function_Rec_unfold[OF cont])
qed

lemma range_iter_break_unfold:
  "ProgramPO.equiv (range_iter_break lo hi body a) (choice
    (MonadErr.bind (testPure (lo < hi)) (\<lambda>_. MonadErr.bind (body lo a)
      (\<lambda>ab. case ab of by_continue a' \<Rightarrow> range_iter_break (lo+1) hi body a' | by_break b \<Rightarrow> break b)))
    (MonadErr.bind (testPure (lo \<ge> hi)) (\<lambda>_. continue a)))"
  using spec[OF range_iter_break_unfold_aux[of hi body], of "(lo,a)"] by (simp add: range_iter_break_f_def)

lemma forset_unfold_aux:
  "\<forall>universe. ProgramPO.equiv (function_Rec (forset_f body) universe)
    (forset_f body (\<lambda>universe. forset universe body) universe)"
proof -
  have cont: "MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program)
    (function_order program_order) (function_equiv program_equiv) (function_olub oLub_program) (forset_f body)"
    unfolding forset_f_def by error_cont_solver
  show ?thesis unfolding forset_def by (rule function_Rec_unfold[OF cont])
qed

lemma forset_unfold:
  "ProgramPO.equiv (forset universe body) (choice
    (MonadErr.bind (get (\<lambda>_ a. universe a)) (\<lambda>a. MonadErr.bind (body a)
      (\<lambda>_. forset (\<lambda>x. universe x \<and> x \<noteq> a) body)))
    (MonadErr.bind (testPure (universe = (\<lambda>_. False))) (\<lambda>_. MonadErr.ret ())))"
  using spec[OF forset_unfold_aux[of body], of universe] by (simp add: forset_def forset_f_def)

lemma list_iter_nil_unfold:
  "ProgramPO.equiv (list_iter body [] b) (MonadErr.ret b)"
  by (simp add: program_equiv_is_record_equality)

lemma list_iter_cons_unfold:
  "ProgramPO.equiv (list_iter body (a#xs) b) (MonadErr.bind (body a b) (list_iter body xs))"
  by (simp add: program_equiv_is_record_equality)

lemma program_Rec_nrm:
  "MonadErr.nrm (program_Rec F) s a t \<longleftrightarrow> (\<exists>n. MonadErr.nrm ((F ^^ n) ProgramPO.bot) s a t)"
  by (simp add: OmegaFix_Operations.Rec_def OmegaFix_Operations.BW_fix_def oLub_program_def bot_program_def ProgramPO.indexed_union_def)

lemma program_Rec_err:
  "MonadErr.err (program_Rec F) s \<longleftrightarrow> (\<exists>n. MonadErr.err ((F ^^ n) ProgramPO.bot) s)"
  by (simp add: OmegaFix_Operations.Rec_def OmegaFix_Operations.BW_fix_def oLub_program_def bot_program_def ProgramPO.indexed_union_def)

lemma function_Rec_nrm:
  "MonadErr.nrm (function_Rec F i) s a t \<longleftrightarrow> (\<exists>n. MonadErr.nrm (((F ^^ n) (\<lambda>_. ProgramPO.bot)) i) s a t)"
  by (simp add: OmegaFix_Operations.Rec_def OmegaFix_Operations.BW_fix_def function_olub_def function_bot_def
      oLub_program_def bot_program_def ProgramPO.indexed_union_def)

lemma function_Rec_err:
  "MonadErr.err (function_Rec F i) s \<longleftrightarrow> (\<exists>n. MonadErr.err (((F ^^ n) (\<lambda>_. ProgramPO.bot)) i) s)"
  by (simp add: OmegaFix_Operations.Rec_def OmegaFix_Operations.BW_fix_def function_olub_def function_bot_def
      oLub_program_def bot_program_def ProgramPO.indexed_union_def)

lemmas source_loop_equations =
  while_unfold[unfolded program_equiv_is_record_equality while_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  whileP_unfold[unfolded program_equiv_is_record_equality whileP_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  whileret_unfold[rule_format, unfolded program_equiv_is_record_equality whileret_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  repeat_break_unfold[rule_format, unfolded program_equiv_is_record_equality repeat_break_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  repeat_break_noin_unfold[unfolded program_equiv_is_record_equality repeat_break_f_noinput_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  range_iter_unfold[unfolded program_equiv_is_record_equality, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  range_iter_break_unfold[unfolded program_equiv_is_record_equality, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  forset_unfold[unfolded program_equiv_is_record_equality, folded dictionary_bind_evaluation dictionary_ret_evaluation]

method_setup unfold_loop = \<open>
  Scan.optional (Scan.lift (Args.$$$ "in" |-- Args.name) >> SOME) NONE >>
    Monad_Methods.loop_method @{thms source_loop_equations}
\<close> "Expand the first instance of each error-loop rule in source order"

method_setup unfold_loop_in = \<open>
  Scan.lift Args.name >> (fn name => Monad_Methods.loop_method @{thms source_loop_equations} (SOME name))
\<close> "Expand source loop instances in one selected error-monad fact"

bundle progerr_syntax
begin
syntax
  "_error_prog_update" :: "id \<Rightarrow> 'a \<Rightarrow> 'b" ("UPDATE _ := _" [0,61] 61)
  "_error_prog_if" :: "id \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd" ("IF _, _ THEN _ ELSE _ FI" [0,0,0,0] 1000)
  "_error_prog_when" :: "id \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" ("WHEN _, _ THEN _ END" [0,0,0] 1000)
  "_error_prog_while" :: "id \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" ("WHILE _, _ DO _ END" [0,0,0] 1000)
  "_error_prog_for" :: "id \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd" ("FOR _ FROM _ TO _ DO _ END" [0,0,0,0] 1000)
  "_error_prog_loop" :: "'a \<Rightarrow> 'b" ("LOOP _ END" [0] 1000)
  "_error_prog_repeat" :: "pttrn \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" ("REPEAT '' _ FROM _ DO _ END" [0,0,0] 1000)
  "_error_prog_break" :: "'a \<Rightarrow> 'b" ("BREAK _" [61] 61)
  "_error_prog_next" :: "'a \<Rightarrow> 'b" ("NEXT _" [61] 61)
  "_error_prog_continue" :: "'a" ("CONTINUE" 1000)
  "_error_prog_choose2" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ }" [31,31] 1000)
  "_error_prog_choose3" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ | _ }" [31,31,31] 1000)
  "_error_prog_choose4" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ | _ | _ }" [31,31,31,31] 1000)
  "_error_prog_choose5" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ | _ | _ | _ }" [31,31,31,31,31] 1000)
  "_error_prog_choose6" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ | _ | _ | _ | _ }" [31,31,31,31,31,31] 1000)
translations
  "UPDATE s := e" == "CONST MonadErrBasic.update' (\<lambda>s. e)"
  "IF s, b THEN c ELSE d FI" == "CONST MonadErrBasic.if_else (\<lambda>s. b) c d"
  "WHEN s, b THEN c END" == "CONST MonadErrBasic.If (\<lambda>s. b) c"
  "WHILE s, b DO c END" == "CONST MonadErrLoop.whileP (\<lambda>s. b) c"
  "FOR i FROM lo TO hi DO c END" == "CONST MonadErrLoop.range_iter lo hi (\<lambda>i _. c) ()"
  "LOOP c END" == "CONST MonadErrLoop.repeat_break_noin c"
  "REPEAT ' p FROM a DO c END" == "CONST MonadErrLoop.repeat_break (\<lambda>p. c) a"
  "BREAK a" == "CONST MonadErrLoop.break a"
  "NEXT a" == "CONST MonadErrLoop.continue a"
  "CONTINUE" == "CONST MonadErrLoop.continue ()"
  "CHOOSE { c1 | c2 }" == "CONST MonadErrBasic.choice c1 (c2)"
  "CHOOSE { c1 | c2 | c3 }" == "CONST MonadErrBasic.choice c1 (CONST MonadErrBasic.choice c2 (c3))"
  "CHOOSE { c1 | c2 | c3 | c4 }" == "CONST MonadErrBasic.choice c1 (CONST MonadErrBasic.choice c2 (CONST MonadErrBasic.choice c3 (c4)))"
  "CHOOSE { c1 | c2 | c3 | c4 | c5 }" == "CONST MonadErrBasic.choice c1 (CONST MonadErrBasic.choice c2 (CONST MonadErrBasic.choice c3 (CONST MonadErrBasic.choice c4 (c5))))"
  "CHOOSE { c1 | c2 | c3 | c4 | c5 | c6 }" == "CONST MonadErrBasic.choice c1 (CONST MonadErrBasic.choice c2 (CONST MonadErrBasic.choice c3 (CONST MonadErrBasic.choice c4 (CONST MonadErrBasic.choice c5 (c6)))))"
end

context monad_cpo
begin
lemmas [error_mc_bind] = mono_cont_bind[folded dictionary_bind_evaluation]
end

lemmas [error_mc_id] = monad_cpo.mono_cont_id[OF function_program_model_axioms]
lemmas [error_mc_bind] = monad_cpo.mono_cont_bind[OF function_program_model_axioms,
  folded dictionary_bind_evaluation]
lemmas [error_mc_choice] = monad_cpo.mono_cont_choice[OF function_program_model_axioms]

context monad_cpo
begin
lemma source_Rec_left [error_rec_left]:
  "mono_cont f \<Longrightarrow>
   (PartialOrder_Setoid.Equiv.equiv EA (OmegaFix_Operations.Rec OA BA f) rhs \<longleftrightarrow> PartialOrder_Setoid.Equiv.equiv EA (f (OmegaFix_Operations.Rec OA BA f)) rhs)"
  using eqv by (meson Rec_unfold equivp_symp equivp_transp)
lemma source_Rec_right [error_rec_right]:
  "mono_cont f \<Longrightarrow>
   (PartialOrder_Setoid.Equiv.equiv EA lhs (OmegaFix_Operations.Rec OA BA f) \<longleftrightarrow> PartialOrder_Setoid.Equiv.equiv EA lhs (f (OmegaFix_Operations.Rec OA BA f)))"
  using eqv by (meson Rec_unfold equivp_symp equivp_transp)
end

lemmas [error_rec_left] = monad_cpo.source_Rec_left[OF function_program_model_axioms]
lemmas [error_rec_right] = monad_cpo.source_Rec_right[OF function_program_model_axioms]


lemma program_source_Rec_left [error_rec_left]:
  assumes mc: "MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program f"
  shows "ProgramPO.equiv (program_Rec f) rhs \<longleftrightarrow> ProgramPO.equiv (f (program_Rec f)) rhs"
  using program_model.source_Rec_left[OF mc] by (simp add: program_equiv_def)
lemma program_source_Rec_right [error_rec_right]:
  assumes mc: "MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program f"
  shows "ProgramPO.equiv lhs (program_Rec f) \<longleftrightarrow> ProgramPO.equiv lhs (f (program_Rec f))"
  using program_model.source_Rec_right[OF mc] by (simp add: program_equiv_def)


context monad_cpo
begin
lemma mc_program_nested_Rec [error_mc_rec]:
  fixes f :: "'a \<Rightarrow> ('s,'b) program \<Rightarrow> ('s,'b) program"
  assumes first: "\<And>x. MonadErr_MonoCont_Operations.mono_cont program_order oLub_program program_order program_equiv oLub_program (f x)"
    and second: "\<And>y. MonadErr_MonoCont_Operations.mono_cont RA OA program_order program_equiv oLub_program (\<lambda>x. f x y)"
  shows "MonadErr_MonoCont_Operations.mono_cont RA OA program_order program_equiv oLub_program (\<lambda>x. program_Rec (f x))"
  apply (rule monad_cpo_pair.mono_cont_Rec)
    apply (unfold monad_cpo_pair_def; intro conjI)
     apply (rule monad_cpo_axioms)
    apply (rule program_model_axioms)
   apply (rule first)
  by (rule second)
lemma mc_function_nested_Rec [error_mc_rec]:
  fixes f :: "'a \<Rightarrow> ('i \<Rightarrow> ('s,'b) program) \<Rightarrow> 'i \<Rightarrow> ('s,'b) program"
  assumes first: "\<And>x. MonadErr_MonoCont_Operations.mono_cont (function_order program_order) (function_olub oLub_program)
      (function_order program_order) (function_equiv program_equiv) (function_olub oLub_program) (f x)"
    and second: "\<And>y. MonadErr_MonoCont_Operations.mono_cont RA OA (function_order program_order) (function_equiv program_equiv)
      (function_olub oLub_program) (\<lambda>x. f x y)"
  shows "MonadErr_MonoCont_Operations.mono_cont RA OA (function_order program_order) (function_equiv program_equiv)
    (function_olub oLub_program) (\<lambda>x. function_Rec (f x))"
  apply (rule monad_cpo_pair.mono_cont_Rec)
    apply (unfold monad_cpo_pair_def; intro conjI)
     apply (rule monad_cpo_axioms)
    apply (rule function_program_model_axioms)
   apply (rule first)
  by (rule second)
lemmas [error_mc_fix] = mc_program_nested_Rec[unfolded OmegaFix_Operations.Rec_def] mc_function_nested_Rec[unfolded OmegaFix_Operations.Rec_def]
end
lemmas [error_mc_rec] = monad_cpo.mc_program_nested_Rec[OF function_program_model_axioms]
  monad_cpo.mc_function_nested_Rec[OF function_program_model_axioms]
lemmas [error_mc_fix] = monad_cpo.mc_program_nested_Rec[OF function_program_model_axioms, unfolded OmegaFix_Operations.Rec_def]
  monad_cpo.mc_function_nested_Rec[OF function_program_model_axioms, unfolded OmegaFix_Operations.Rec_def]

local_setup \<open>Monad_Methods.register_methods "MonadErr"
  [("unfold_loop", "MonadErrLoop.unfold_loop"),
   ("unfold_loop_in", "MonadErrLoop.unfold_loop_in"),
   ("mono_cont_auto", "MonadErrLoop.mono_cont_auto"),
   ("unfold_rec", "MonadErrLoop.unfold_rec"),
   ("unfold_rec_in", "MonadErrLoop.unfold_rec_in")]\<close>

unbundle no proper_relation_syntax

end
