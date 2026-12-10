theory TraceLogic
  imports Main
begin

lemma cons_eq_singleton_app: "(x::'a) # xs = [x] @ xs"
  by simp

definition trace_and :: "('tr \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    ('tr \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 'tr \<Rightarrow> nat \<Rightarrow> bool" where
  "trace_and P Q tr i \<longleftrightarrow> P tr i \<and> Q tr i"

definition trace_implies :: "('tr \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    ('tr \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 'tr \<Rightarrow> nat \<Rightarrow> bool" where
  "trace_implies P Q tr i \<longleftrightarrow> (P tr i \<longrightarrow> Q tr i)"

type_synonym ('t,'s) Atom = "'t \<times> 's \<Rightarrow> bool"

definition tAtom :: "'t \<Rightarrow> ('t,'s) Atom" where
  "tAtom t = (\<lambda>(t',s). t = t')"

definition sAtom :: "('s \<Rightarrow> bool) \<Rightarrow> ('t,'s) Atom" where
  "sAtom P = (\<lambda>(t,s). P s)"

definition tsAtom :: "'t \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('t,'s) Atom" where
  "tsAtom t P = (\<lambda>(t',s). t = t' \<and> P s)"

definition lift :: "('t,'s) Atom \<Rightarrow> ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "lift A tr i \<longleftrightarrow> (if i-1 < length tr then A (tr ! (i-1)) else False)"

definition alw :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "alw P tr i \<longleftrightarrow> (\<forall>j. 1 \<le> j \<and> j \<le> i \<longrightarrow> P tr j)"

definition "have" :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "have P tr i \<longleftrightarrow> (\<exists>j. 1 \<le> j \<and> j \<le> i \<and> P tr j)"

definition implies :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
  (('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
  ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where "implies P Q = trace_implies P Q"
definition both :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
  (('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
  ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where "both P Q = trace_and P Q"

definition last_satisfy :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    ('t \<times> 's) list \<Rightarrow> bool" where
  "last_satisfy P tr \<longleftrightarrow> P tr (length tr)"

definition have_first :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "have_first P tr i \<longleftrightarrow>
    (\<exists>j. 1 \<le> j \<and> j \<le> i \<and> P tr j \<and> (\<forall>k. 1 \<le> k \<and> k < j \<longrightarrow> \<not> P tr k))"

definition have_once :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "have_once P tr i \<longleftrightarrow> (\<exists>!j. 1 \<le> j \<and> j \<le> i \<and> P tr j)"

definition before_eq :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    (('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "before_eq P Q tr i \<longleftrightarrow>
    (\<exists>j. 1 \<le> j \<and> j \<le> i \<and> P tr j \<and> (\<forall>k. 1 \<le> k \<and> k \<le> j \<longrightarrow> \<not> Q tr k))"

definition before :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    (('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "before P Q tr i \<longleftrightarrow>
    (\<exists>j. 1 \<le> j \<and> j \<le> i \<and> P tr j \<and> (\<forall>k. 1 \<le> k \<and> k < j \<longrightarrow> \<not> Q tr k))"

definition before_weak :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    (('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "before_weak P Q tr i \<longleftrightarrow> before P Q tr i \<or> \<not> have Q tr i"

definition have_both :: "(('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    (('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> ('t \<times> 's) list \<Rightarrow> nat \<Rightarrow> bool" where
  "have_both P Q tr i \<longleftrightarrow> (\<exists>j. 1 \<le> j \<and> j \<le> i \<and> P tr j \<and> Q tr j)"

type_synonym 's SAtom = "'s \<Rightarrow> bool"

definition sLift :: "'s SAtom \<Rightarrow> 's list \<Rightarrow> nat \<Rightarrow> bool" where
  "sLift A tr i \<longleftrightarrow> (if i-1 < length tr then A (tr ! (i-1)) else False)"

definition alwS :: "('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 's list \<Rightarrow> nat \<Rightarrow> bool" where
  "alwS P tr i \<longleftrightarrow> (\<forall>j. 1 \<le> j \<and> j \<le> i \<longrightarrow> P tr j)"

definition haveS :: "('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 's list \<Rightarrow> nat \<Rightarrow> bool" where
  "haveS P tr i \<longleftrightarrow> (\<exists>j. 1 \<le> j \<and> j \<le> i \<and> P tr j)"

definition impliesS :: "('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
  ('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 's list \<Rightarrow> nat \<Rightarrow> bool"
  where "impliesS P Q = trace_implies P Q"
definition bothS :: "('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
  ('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 's list \<Rightarrow> nat \<Rightarrow> bool"
  where "bothS P Q = trace_and P Q"

definition last_satisfyS :: "('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 's list \<Rightarrow> bool" where
  "last_satisfyS P tr \<longleftrightarrow> P tr (length tr)"

definition have_firstS :: "('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 's list \<Rightarrow> nat \<Rightarrow> bool" where
  "have_firstS P tr i \<longleftrightarrow>
    (\<exists>j. 1 \<le> j \<and> j \<le> i \<and> P tr j \<and> (\<forall>k. 1 \<le> k \<and> k < j \<longrightarrow> \<not> P tr k))"

definition have_onceS :: "('s list \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> 's list \<Rightarrow> nat \<Rightarrow> bool" where
  "have_onceS P tr i \<longleftrightarrow> (\<exists>!j. 1 \<le> j \<and> j \<le> i \<and> P tr j)"

bundle trace_syntax
begin
notation tAtom ("t\<up> _" [1000] 999)
notation sAtom ("s\<up> _" [1000] 999)
notation tsAtom ("ts\<up> _ _" [1000,1000] 999)
notation sLift ("S\<up> _" [1000] 999)
notation both (infixl "\<and>\<^sub>t" 60)
notation bothS (infixl "\<and>\<^sub>S" 60)
notation implies (infixr "\<longrightarrow>\<^sub>t" 55)
notation impliesS (infixr "\<longrightarrow>\<^sub>S" 55)
notation lift ("\<up>\<^sub>t _" [1000] 999)
syntax
  "_trace_last" :: "'a \<Rightarrow> 'b \<Rightarrow> bool" (infix "\<Turnstile>\<^sub>t" 40)
  "_state_trace_last" :: "'a \<Rightarrow> 'b \<Rightarrow> bool" (infix "\<Turnstile>\<^sub>S" 40)
translations
  "tr \<Turnstile>\<^sub>t P" == "CONST TraceLogic.last_satisfy P tr"
  "tr \<Turnstile>\<^sub>S P" == "CONST TraceLogic.last_satisfyS P tr"
end

unbundle trace_syntax

type_synonym 's STR = "'s list"

lemma singleton_haveS_atom: "[x] \<Turnstile>\<^sub>S haveS (S\<up> a) \<longleftrightarrow> a x"
  unfolding last_satisfyS_def haveS_def sLift_def
  by (auto; presburger)

lemma singleton_alwS_atom: "[x] \<Turnstile>\<^sub>S alwS (S\<up> a) \<longleftrightarrow> a x"
  unfolding last_satisfyS_def alwS_def sLift_def
  by (auto; presburger)

lemma nil_alwS: "[] \<Turnstile>\<^sub>S alwS P"
  unfolding last_satisfyS_def alwS_def by simp

lemma not_nil_haveS: "\<not> ([] \<Turnstile>\<^sub>S haveS P)"
  unfolding last_satisfyS_def haveS_def by simp

lemma app_lastS_atom: "tr @ [x] \<Turnstile>\<^sub>S (S\<up> a) \<longleftrightarrow> a x"
  unfolding last_satisfyS_def sLift_def by simp

lemma lastS_atom_implies:
  "(\<And>x. a0 x \<Longrightarrow> a1 x) \<Longrightarrow> tr \<Turnstile>\<^sub>S (S\<up> a0) \<Longrightarrow>
    tr \<Turnstile>\<^sub>S (S\<up> a1)"
  unfolding last_satisfyS_def sLift_def by (auto split: if_splits)

lemma last_haveS_atom:
  assumes H: "tr \<Turnstile>\<^sub>S (S\<up> a)"
  shows "tr \<Turnstile>\<^sub>S haveS (S\<up> a)"
proof -
  have pos: "1 \<le> length tr"
    using H unfolding last_satisfyS_def sLift_def by (auto split: if_splits; arith)
  show ?thesis
    using H pos unfolding last_satisfyS_def haveS_def
    by (intro exI[where x="length tr"]) simp
qed

lemma haveS_atom_conseq:
  "(\<And>x. a0 x \<Longrightarrow> a1 x) \<Longrightarrow> tr \<Turnstile>\<^sub>S haveS (S\<up> a0) \<Longrightarrow>
    tr \<Turnstile>\<^sub>S haveS (S\<up> a1)"
  unfolding last_satisfyS_def haveS_def sLift_def by (auto split: if_splits)

lemma app_haveS_atom:
  "tr1 @ tr2 \<Turnstile>\<^sub>S haveS (S\<up> a) \<longleftrightarrow>
    (tr1 \<Turnstile>\<^sub>S haveS (S\<up> a)) \<or> (tr2 \<Turnstile>\<^sub>S haveS (S\<up> a))"
proof -
  have characterize: "tr \<Turnstile>\<^sub>S haveS (S\<up> a) \<longleftrightarrow> (\<exists>x\<in>set tr. a x)" for tr
  proof -
    have "tr \<Turnstile>\<^sub>S haveS (S\<up> a) \<longleftrightarrow> (\<exists>i<length tr. a (tr ! i))"
      unfolding last_satisfyS_def haveS_def sLift_def
    proof
      assume H: "\<exists>j. 1 \<le> j \<and> j \<le> length tr \<and>
        (if j-1 < length tr then a (tr ! (j-1)) else False)"
      then obtain j where j: "1 \<le> j" "j \<le> length tr" "a (tr ! (j-1))"
        by (auto split: if_splits)
      have "j-1 < length tr" using j(1,2) by arith
      then show "\<exists>i<length tr. a (tr ! i)" using j(3) by blast
    next
      assume "\<exists>i<length tr. a (tr ! i)"
      then obtain i where i: "i < length tr" "a (tr ! i)" by blast
      show "\<exists>j. 1 \<le> j \<and> j \<le> length tr \<and>
        (if j-1 < length tr then a (tr ! (j-1)) else False)"
        using i by (intro exI[where x="Suc i"]) auto
    qed
    also have "\<dots> \<longleftrightarrow> (\<exists>x\<in>set tr. a x)" by (auto simp: set_conv_nth)
    finally show ?thesis .
  qed
  show ?thesis by (auto simp: characterize)
qed

lemma app_last_haveS_atom: "a x \<Longrightarrow> tr @ [x] \<Turnstile>\<^sub>S haveS (S\<up> a)"
  by (simp add: app_haveS_atom singleton_haveS_atom)

lemma haveS_app_l:
  "tr1 \<Turnstile>\<^sub>S haveS (S\<up> a) \<Longrightarrow> tr1 @ tr2 \<Turnstile>\<^sub>S haveS (S\<up> a)"
  by (simp add: app_haveS_atom)

lemma haveS_app_r:
  "tr2 \<Turnstile>\<^sub>S haveS (S\<up> a) \<Longrightarrow> tr1 @ tr2 \<Turnstile>\<^sub>S haveS (S\<up> a)"
  by (simp add: app_haveS_atom)

lemma haveS_app_single_inv:
  "tr @ [x] \<Turnstile>\<^sub>S haveS (S\<up> a) \<Longrightarrow>
    (tr \<Turnstile>\<^sub>S haveS (S\<up> a)) \<or> a x"
  by (simp add: app_haveS_atom singleton_haveS_atom)

lemma nth_error_last_nonempty:
  "xs \<noteq> [] \<Longrightarrow>
    (if length xs - 1 < length xs then Some (xs ! (length xs - 1)) else None) =
      Some (if xs = [] then d else last xs)"
  by (simp add: last_conv_nth)

lemma nth_lastS_nonempty:
  "xs \<noteq> [] \<Longrightarrow>
    (if length xs - 1 < length xs then xs ! (length xs - 1) else d) =
      (if xs = [] then d else last xs)"
  by (simp add: last_conv_nth)

lemma last_state_satisfy:
  "tr \<noteq> [] \<Longrightarrow> P (if tr = [] then d else last tr) \<Longrightarrow> tr \<Turnstile>\<^sub>S (S\<up> P)"
  unfolding last_satisfyS_def sLift_def by (simp add: last_conv_nth)

lemma haveS_exists_nth:
  assumes "tr \<Turnstile>\<^sub>S haveS (S\<up> P)"
  shows "\<exists>i. i < length tr \<and> P (if i < length tr then tr ! i else d)"
proof -
  obtain j where j: "1 \<le> j" "j \<le> length tr" "P (tr ! (j-1))"
    using assms unfolding last_satisfyS_def haveS_def sLift_def by (auto split: if_splits)
  have "j-1 < length tr" using j(1,2) by arith
  then show ?thesis using j(3) by auto
qed

lemma nth_haveS:
  "i < length tr \<Longrightarrow> P (if i < length tr then tr ! i else d) \<Longrightarrow>
    tr \<Turnstile>\<^sub>S haveS (S\<up> P)"
  unfolding last_satisfyS_def haveS_def sLift_def
  by (rule exI[where x="Suc i"]) simp

type_synonym ('t,'s) TR = "('t \<times> 's) list"

lemma singleton_have_atom: "[x] \<Turnstile>\<^sub>t have (\<up>\<^sub>t a) \<longleftrightarrow> a x"
  unfolding last_satisfy_def have_def lift_def by (auto; presburger)

lemma singleton_alw_atom: "[x] \<Turnstile>\<^sub>t alw (\<up>\<^sub>t a) \<longleftrightarrow> a x"
  unfolding last_satisfy_def alw_def lift_def by (auto; presburger)

lemma nil_alw: "[] \<Turnstile>\<^sub>t alw P"
  unfolding last_satisfy_def alw_def by simp

lemma not_nil_have: "\<not> ([] \<Turnstile>\<^sub>t have P)"
  unfolding last_satisfy_def have_def by simp

lemma app_last_atom: "tr @ [x] \<Turnstile>\<^sub>t (\<up>\<^sub>t a) \<longleftrightarrow> a x"
  unfolding last_satisfy_def lift_def by simp

lemma last_atom_implies:
  "(\<And>x. a0 x \<Longrightarrow> a1 x) \<Longrightarrow> tr \<Turnstile>\<^sub>t (\<up>\<^sub>t a0) \<Longrightarrow>
    tr \<Turnstile>\<^sub>t (\<up>\<^sub>t a1)"
  unfolding last_satisfy_def lift_def by (auto split: if_splits)

lemma last_have_atom:
  "tr \<Turnstile>\<^sub>t (\<up>\<^sub>t a) \<Longrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)"
  using last_haveS_atom[where tr=tr and a=a]
  unfolding last_satisfy_def lift_def have_def last_satisfyS_def sLift_def haveS_def .

lemma have_atom_conseq:
  assumes mono: "\<And>x. a0 x \<Longrightarrow> a1 x" and H: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t a0)"
  shows "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t a1)"
proof -
  obtain j where j: "1 \<le> j" "j \<le> length tr" and A: "lift a0 tr j"
    using H unfolding last_satisfy_def have_def by blast
  have step: "a0 (tr ! (j-1)) \<Longrightarrow> a1 (tr ! (j-1))" by (rule mono)
  have "lift a1 tr j" using A step unfolding lift_def by (auto split: if_splits)
  with j show ?thesis unfolding last_satisfy_def have_def by blast
qed

lemma have_tsatom_conseq:
  "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow>
    tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a P)) \<Longrightarrow>
    tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a Q))"
  unfolding last_satisfy_def have_def lift_def tsAtom_def by (auto split: if_splits prod.splits)

lemma app_have_atom:
  "tr1 @ tr2 \<Turnstile>\<^sub>t have (\<up>\<^sub>t a) \<longleftrightarrow>
    (tr1 \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)) \<or> (tr2 \<Turnstile>\<^sub>t have (\<up>\<^sub>t a))"
  using app_haveS_atom[of a tr1 tr2]
  unfolding last_satisfy_def lift_def have_def last_satisfyS_def sLift_def haveS_def .

lemma app_alw_atom:
  "tr1 @ tr2 \<Turnstile>\<^sub>t alw (\<up>\<^sub>t a) \<longleftrightarrow>
    (tr1 \<Turnstile>\<^sub>t alw (\<up>\<^sub>t a)) \<and> (tr2 \<Turnstile>\<^sub>t alw (\<up>\<^sub>t a))"
proof -
  have char: "tr \<Turnstile>\<^sub>t alw (\<up>\<^sub>t a) \<longleftrightarrow> (\<forall>x\<in>set tr. a x)" for tr
  proof
    assume H: "tr \<Turnstile>\<^sub>t alw (\<up>\<^sub>t a)"
    show "\<forall>x\<in>set tr. a x"
    proof (intro ballI)
      fix x assume "x \<in> set tr"
      then obtain i where i: "i < length tr" "x = tr ! i" by (auto simp: in_set_conv_nth)
      have "lift a tr (Suc i)" using H i(1)
        unfolding last_satisfy_def alw_def by auto
      then show "a x" unfolding lift_def using i by simp
    qed
  next
    assume H: "\<forall>x\<in>set tr. a x"
    show "tr \<Turnstile>\<^sub>t alw (\<up>\<^sub>t a)"
      unfolding last_satisfy_def alw_def lift_def
    proof (intro allI impI)
      fix j assume j: "1 \<le> j \<and> j \<le> length tr"
      have index: "j-1 < length tr" using j by arith
      show "if j-1 < length tr then a (tr ! (j-1)) else False"
        using H nth_mem[OF index] index by auto
    qed
  qed
  show ?thesis by (auto simp: char)
qed

lemma app_last_have_atom: "a x \<Longrightarrow> tr @ [x] \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)"
  by (simp add: app_have_atom singleton_have_atom)

lemma have_tsatom_tatom:
  "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a P)) \<Longrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (t\<up> a))"
  unfolding last_satisfy_def have_def lift_def tsAtom_def tAtom_def
  by (auto split: if_splits prod.splits)

lemma have_tsatom_satom:
  "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a P)) \<Longrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (s\<up> P))"
  unfolding last_satisfy_def have_def lift_def tsAtom_def sAtom_def
  by (auto split: if_splits prod.splits)

lemma have_implies_have_first:
  assumes "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)"
  shows "tr \<Turnstile>\<^sub>t have_first (\<up>\<^sub>t a)"
proof -
  obtain n where n: "1 \<le> n" "n \<le> length tr" "lift a tr n"
    using assms unfolding last_satisfy_def have_def by blast
  let ?P = "\<lambda>j. 1 \<le> j \<and> j \<le> length tr \<and> lift a tr j"
  have exists: "\<exists>j. ?P j" using n by blast
  have hit: "?P (Least ?P)" by (rule LeastI_ex[OF exists])
  have first: "\<not> lift a tr k" if k: "1 \<le> k" "k < Least ?P" for k
  proof
    assume A: "lift a tr k"
    have "?P k" using hit k A by auto
    then have "Least ?P \<le> k" by (rule Least_le)
    with k(2) show False by arith
  qed
  show ?thesis unfolding last_satisfy_def have_first_def using hit first by blast
qed

lemma before_exclude_middle:
  assumes "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)" "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t b)"
  shows "(tr \<Turnstile>\<^sub>t before (\<up>\<^sub>t a) (\<up>\<^sub>t b)) \<or>
    (tr \<Turnstile>\<^sub>t before (\<up>\<^sub>t b) (\<up>\<^sub>t a))"
proof -
  obtain n where n: "1 \<le> n" "n \<le> length tr" "lift a tr n"
    "\<And>k. 1 \<le> k \<Longrightarrow> k < n \<Longrightarrow> \<not> lift a tr k"
    using have_implies_have_first[OF assms(1)] unfolding last_satisfy_def have_first_def by blast
  obtain m where m: "1 \<le> m" "m \<le> length tr" "lift b tr m"
    "\<And>k. 1 \<le> k \<Longrightarrow> k < m \<Longrightarrow> \<not> lift b tr k"
    using have_implies_have_first[OF assms(2)] unfolding last_satisfy_def have_first_def by blast
  show ?thesis
  proof (cases "n \<le> m")
    case True
    have "\<not> lift b tr k" if "1 \<le> k" "k<n" for k
      using that True m(4) by (meson less_le_trans)
    with n(1-3) show ?thesis unfolding last_satisfy_def before_def by blast
  next
    case False
    have "\<not> lift a tr k" if "1 \<le> k" "k<m" for k
      using that False n(4) by (meson less_trans not_le_imp_less)
    with m(1-3) show ?thesis unfolding last_satisfy_def before_def by blast
  qed
qed

lemma before_eq_exclude_middle:
  assumes "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)" "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t b)"
  shows "(tr \<Turnstile>\<^sub>t before_eq (\<up>\<^sub>t a) (\<up>\<^sub>t b)) \<or>
    (tr \<Turnstile>\<^sub>t before_eq (\<up>\<^sub>t b) (\<up>\<^sub>t a)) \<or>
    (tr \<Turnstile>\<^sub>t have_both (\<up>\<^sub>t a) (\<up>\<^sub>t b))"
proof -
  obtain n where n: "1 \<le> n" "n \<le> length tr" "lift a tr n"
    "\<And>k. 1 \<le> k \<Longrightarrow> k < n \<Longrightarrow> \<not> lift a tr k"
    using have_implies_have_first[OF assms(1)] unfolding last_satisfy_def have_first_def by blast
  obtain m where m: "1 \<le> m" "m \<le> length tr" "lift b tr m"
    "\<And>k. 1 \<le> k \<Longrightarrow> k < m \<Longrightarrow> \<not> lift b tr k"
    using have_implies_have_first[OF assms(2)] unfolding last_satisfy_def have_first_def by blast
  show ?thesis
  proof (cases "n<m")
    case True
    have "\<not> lift b tr k" if "1 \<le> k" "k\<le>n" for k
      using that True m(4) by (meson le_less_trans)
    with n(1-3) show ?thesis unfolding last_satisfy_def before_eq_def by blast
  next
    case False
    show ?thesis
    proof (cases "m<n")
      case True
      have "\<not> lift a tr k" if "1 \<le> k" "k\<le>m" for k
        using that True n(4) by (meson le_less_trans)
      with m(1-3) show ?thesis unfolding last_satisfy_def before_eq_def by blast
    next
      case F: False
      have "n=m" using False F by arith
      with n m show ?thesis unfolding last_satisfy_def have_both_def by blast
    qed
  qed
qed

lemma not_nil_before: "\<not> ([] \<Turnstile>\<^sub>t before (\<up>\<^sub>t a) (\<up>\<^sub>t b))"
  unfolding last_satisfy_def before_def by simp

lemma not_nil_before_eq: "\<not> ([] \<Turnstile>\<^sub>t before_eq (\<up>\<^sub>t a) (\<up>\<^sub>t b))"
  unfolding last_satisfy_def before_eq_def by simp

lemma have_not_before:
  "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t a) \<Longrightarrow> \<not> (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t b)) \<Longrightarrow>
    tr \<Turnstile>\<^sub>t before (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
  unfolding last_satisfy_def have_def before_def by (meson le_trans less_imp_le)

lemma lift_append_left:
  assumes "1 \<le> j" "j \<le> length xs"
  shows "lift a (xs @ ys) j = lift a xs j"
proof -
  have "j-1 < length xs" using assms by arith
  then show ?thesis unfolding lift_def by (simp add: nth_append)
qed

lemma lift_append_right:
  assumes "length xs < j"
  shows "lift a (xs @ ys) j = lift a ys (j - length xs)"
proof -
  have I: "\<not> j-1 < length xs" "j-1-length xs=j-length xs-1"
    "(j-1 < length xs + length ys) = (j-length xs-1 < length ys)"
    using assms by arith+
  show ?thesis unfolding lift_def by (simp only: length_append nth_append I if_False)
qed

lemma before_app:
  assumes "xs \<Turnstile>\<^sub>t before (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
  shows "xs @ ys \<Turnstile>\<^sub>t before (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
proof -
  obtain j where j: "1 \<le> j" "j \<le> length xs" "lift a xs j"
    and first: "\<And>k. 1 \<le> k \<Longrightarrow> k<j \<Longrightarrow> \<not> lift b xs k"
    using assms unfolding last_satisfy_def before_def by blast
  have hit: "lift a (xs@ys) j" using j lift_append_left by blast
  have no: "\<not> lift b (xs@ys) k" if "1 \<le> k" "k<j" for k
  proof -
    have "k\<le>length xs" using that j by arith
    then show ?thesis using lift_append_left[OF that(1), of xs b ys] first[OF that] by simp
  qed
  have bound: "j \<le> length (xs@ys)" using j by simp
  show ?thesis unfolding last_satisfy_def before_def using j(1) bound hit no by blast
qed

lemma before_weak_app:
  "xs \<Turnstile>\<^sub>t before_weak (\<up>\<^sub>t a) (\<up>\<^sub>t b) \<Longrightarrow>
    \<not> (ys \<Turnstile>\<^sub>t have (\<up>\<^sub>t b)) \<Longrightarrow>
    xs @ ys \<Turnstile>\<^sub>t before_weak (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
  unfolding before_weak_def last_satisfy_def
  using before_app app_have_atom unfolding last_satisfy_def by blast

lemma singleton_have_once:
  "[x] \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t a) \<longleftrightarrow> a x"
  unfolding last_satisfy_def have_once_def lift_def
  by (auto simp: le_Suc_eq)

lemma have_once_implies_have:
  "tr \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t a) \<Longrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)"
  unfolding last_satisfy_def have_once_def have_def by blast

lemma have_once_app_l:
  assumes H: "xs \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t a)"
    and N: "\<not> (ys \<Turnstile>\<^sub>t have (\<up>\<^sub>t a))"
  shows "xs @ ys \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t a)"
proof -
  obtain j where j: "1 \<le> j" "j \<le> length xs" "lift a xs j"
    and unique: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> length xs \<Longrightarrow> lift a xs k \<Longrightarrow> k=j"
    using H unfolding last_satisfy_def have_once_def by blast
  have no_right: "\<not> lift a ys k" if "1 \<le> k" "k \<le> length ys" for k
    using N that unfolding last_satisfy_def have_def by blast
  have unique_app: "k=j" if k: "1 \<le> k" "k \<le> length (xs@ys)" "lift a (xs@ys) k" for k
  proof (cases "k \<le> length xs")
    case True
    show ?thesis by (rule unique[OF k(1) True]) (use k(3) lift_append_left[OF k(1) True] in blast)
  next
    case False
    have "1 \<le> k-length xs" "k-length xs \<le> length ys" using k False by auto
    with no_right[of "k-length xs"] k(3) lift_append_right[of xs k a ys] False show ?thesis by auto
  qed
  have hit: "lift a (xs@ys) j" using lift_append_left[OF j(1,2), of a ys] j(3) by simp
  show ?thesis unfolding last_satisfy_def have_once_def
  proof (rule ex1I[where a=j])
    show "1 \<le> j \<and> j \<le> length (xs@ys) \<and> lift a (xs@ys) j" using j hit by simp
  next
    fix k assume "1 \<le> k \<and> k \<le> length (xs@ys) \<and> lift a (xs@ys) k"
    then show "k=j" by (blast intro: unique_app)
  qed
qed

lemma have_once_app_r:
  assumes H: "ys \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t a)"
    and N: "\<not> (xs \<Turnstile>\<^sub>t have (\<up>\<^sub>t a))"
  shows "xs @ ys \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t a)"
proof -
  obtain j where j: "1 \<le> j" "j \<le> length ys" "lift a ys j"
    and unique: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> length ys \<Longrightarrow> lift a ys k \<Longrightarrow> k=j"
    using H unfolding last_satisfy_def have_once_def by blast
  have unique_app: "k=j+length xs" if k: "1 \<le> k" "k \<le> length (xs@ys)" "lift a (xs@ys) k" for k
  proof (cases "k \<le> length xs")
    case True
    have "lift a xs k" using k(3) lift_append_left[OF k(1) True] by blast
    with N k True show ?thesis unfolding last_satisfy_def have_def by blast
  next
    case False
    have bounds: "1 \<le> k-length xs" "k-length xs \<le> length ys" using k False by auto
    have hit: "lift a ys (k-length xs)" using k(3) False lift_append_right[of xs k a ys] by auto
    have "k-length xs=j" by (rule unique[OF bounds hit])
    with False show ?thesis by arith
  qed
  have hit: "lift a (xs@ys) (j+length xs)"
    using j lift_append_right[of xs "j+length xs" a ys] by simp
  show ?thesis unfolding last_satisfy_def have_once_def
  proof (rule ex1I[where a="j+length xs"])
    show "1 \<le> j+length xs \<and> j+length xs \<le> length (xs@ys) \<and> lift a (xs@ys) (j+length xs)"
      using j hit by simp
  next
    fix k assume "1 \<le> k \<and> k \<le> length (xs@ys) \<and> lift a (xs@ys) k"
    then show "k=j+length xs" by (blast intro: unique_app)
  qed
qed

lemma have_once_before_have_implies_have_both:
  assumes last: "tr \<Turnstile>\<^sub>t (\<up>\<^sub>t a)"
    and once: "tr \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t a)"
    and B: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t b)"
    and weak: "tr \<Turnstile>\<^sub>t before_weak (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
  shows "tr \<Turnstile>\<^sub>t have_both (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
proof -
  obtain m where m: "1\<le>m" "m\<le>length tr" "lift b tr m"
    using B unfolding last_satisfy_def have_def by blast
  have nonempty: "1\<le>length tr" using m by arith
  have A: "lift a tr (length tr)" using last unfolding last_satisfy_def .
  have only: "n=length tr" if "1\<le>n" "n\<le>length tr" "lift a tr n" for n
    using once that nonempty A unfolding last_satisfy_def have_once_def by blast
  obtain n where n: "1\<le>n" "n\<le>length tr" "lift a tr n"
    and first: "\<And>k. 1\<le>k \<Longrightarrow> k<n \<Longrightarrow> \<not> lift b tr k"
    using weak B unfolding last_satisfy_def before_weak_def before_def have_def by blast
  have nlast: "n=length tr" by (rule only[OF n])
  have "m=length tr" using first[OF m(1)] m(2,3) nlast by (meson le_neq_implies_less)
  with nonempty A m(3) show ?thesis unfolding last_satisfy_def have_both_def by blast
qed

lemma lift_prefix_if_no_suffix:
  assumes H: "1 \<le> j" "j \<le> length (xs@ys)" "lift a (xs@ys) j"
    and N: "\<not> (ys \<Turnstile>\<^sub>t have (\<up>\<^sub>t a))"
  shows "j \<le> length xs \<and> lift a xs j"
proof (cases "j \<le> length xs")
  case True
  with H lift_append_left show ?thesis by blast
next
  case False
  have "1 \<le> j-length xs" "j-length xs \<le> length ys" using H False by auto
  with lift_append_right[of xs j a ys] False H(3) N show ?thesis
    unfolding last_satisfy_def have_def by auto
qed

lemma before_elim:
  "xs@ys \<Turnstile>\<^sub>t before (\<up>\<^sub>t a) (\<up>\<^sub>t b) \<Longrightarrow>
    \<not> (ys \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)) \<Longrightarrow>
    xs \<Turnstile>\<^sub>t before (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
  unfolding last_satisfy_def before_def
  using lift_prefix_if_no_suffix lift_append_left unfolding last_satisfy_def by (meson less_imp_le le_trans)

lemma before_eq_elim:
  "xs@ys \<Turnstile>\<^sub>t before_eq (\<up>\<^sub>t a) (\<up>\<^sub>t b) \<Longrightarrow>
    \<not> (ys \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)) \<Longrightarrow>
    xs \<Turnstile>\<^sub>t before_eq (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
  unfolding last_satisfy_def before_eq_def
  using lift_prefix_if_no_suffix lift_append_left unfolding last_satisfy_def by (meson le_trans)

lemma before_weak_elim:
  "xs@ys \<Turnstile>\<^sub>t before_weak (\<up>\<^sub>t a) (\<up>\<^sub>t b) \<Longrightarrow>
    \<not> (ys \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)) \<Longrightarrow>
    xs \<Turnstile>\<^sub>t before_weak (\<up>\<^sub>t a) (\<up>\<^sub>t b)"
  using before_elim app_have_atom unfolding last_satisfy_def before_weak_def by blast

lemma latter_occur_not_before:
  "\<not> (xs \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)) \<Longrightarrow>
    xs \<Turnstile>\<^sub>t have (\<up>\<^sub>t b) \<Longrightarrow>
    \<not> (xs@ys \<Turnstile>\<^sub>t before (\<up>\<^sub>t a) (\<up>\<^sub>t b))"
  unfolding last_satisfy_def have_def before_def
  using lift_append_left unfolding last_satisfy_def
  by (meson le_trans not_le_imp_less)

lemma latter_occur_not_before_eq:
  "\<not> (xs \<Turnstile>\<^sub>t have (\<up>\<^sub>t a)) \<Longrightarrow>
    xs \<Turnstile>\<^sub>t have (\<up>\<^sub>t b) \<Longrightarrow>
    \<not> (xs@ys \<Turnstile>\<^sub>t before_eq (\<up>\<^sub>t a) (\<up>\<^sub>t b))"
  unfolding last_satisfy_def have_def before_eq_def
  using lift_append_left unfolding last_satisfy_def
  by (meson le_trans linear)

lemma not_before_eq_refl:
  "\<not> (tr \<Turnstile>\<^sub>t before_eq (\<up>\<^sub>t a) (\<up>\<^sub>t a))"
  unfolding last_satisfy_def before_eq_def by blast

lemma have_alw_have:
  "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a P)) \<Longrightarrow>
    tr \<Turnstile>\<^sub>t alw (\<up>\<^sub>t (s\<up> Q)) \<Longrightarrow>
    tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a (\<lambda>s. P s \<and> Q s)))"
  unfolding last_satisfy_def have_def alw_def lift_def tsAtom_def sAtom_def
  by (auto split: if_splits prod.splits)

lemma have_global_prop_s:
  "P \<Longrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (s\<up> Q)) \<Longrightarrow>
    tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (s\<up> (\<lambda>s. Q s \<and> P)))"
  unfolding last_satisfy_def have_def lift_def sAtom_def by (auto split: if_splits prod.splits)

lemma have_global_prop_ts:
  "P \<Longrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a Q)) \<Longrightarrow>
    tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a (\<lambda>s. Q s \<and> P)))"
  unfolding last_satisfy_def have_def lift_def tsAtom_def by (auto split: if_splits prod.splits)

lemma have_tsatom_exclude_middle:
  assumes H: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (t\<up> a))"
  shows "
    (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a P))) \<or>
    (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a (\<lambda>s. \<not> P s))))"
proof -
  obtain j where j: "1\<le>j" "j\<le>length tr" "lift (tAtom a) tr j"
    using H unfolding last_satisfy_def have_def by blast
  show ?thesis
  proof (cases "P (snd (tr!(j-1)))")
    case True
    have "lift (tsAtom a P) tr j" using j(3) True
      unfolding lift_def tAtom_def tsAtom_def by (auto split: if_splits prod.splits)
    with j(1,2) show ?thesis unfolding last_satisfy_def have_def by blast
  next
    case False
    have "lift (tsAtom a (\<lambda>s. \<not>P s)) tr j" using j(3) False
      unfolding lift_def tAtom_def tsAtom_def by (auto split: if_splits prod.splits)
    with j(1,2) show ?thesis unfolding last_satisfy_def have_def by blast
  qed
qed

lemma have_once_satom_conj:
  assumes once: "tr \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t (t\<up> a))"
    and P: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a P))"
    and Q: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a Q))"
  shows "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> a (\<lambda>s. P s \<and> Q s)))"
proof -
  obtain j where j: "1\<le>j" "j\<le>length tr" "lift (tsAtom a P) tr j"
    using P unfolding last_satisfy_def have_def by blast
  obtain k where k: "1\<le>k" "k\<le>length tr" "lift (tsAtom a Q) tr k"
    using Q unfolding last_satisfy_def have_def by blast
  have tag: "lift (tAtom a) tr j" "lift (tAtom a) tr k"
    using j(3) k(3) unfolding lift_def tAtom_def tsAtom_def
    by (auto split: if_splits prod.splits)
  have same: "j=k" using once j(1,2) k(1,2) tag
    unfolding last_satisfy_def have_once_def by blast
  have "lift (tsAtom a (\<lambda>s. P s \<and> Q s)) tr j"
    using j(3) k(3)[unfolded same[symmetric]]
    unfolding lift_def tsAtom_def by (auto split: if_splits prod.splits)
  with j(1,2) show ?thesis unfolding last_satisfy_def have_def by blast
qed

definition trace_nat :: "(nat,nat) TR" where
  "trace_nat = [(1,1),(2,2),(3,3),(4,4)]"

lemma trace_nat_prop1:
  "trace_nat \<Turnstile>\<^sub>t alw (\<up>\<^sub>t (\<lambda>(t,s). t=s))"
  unfolding trace_nat_def last_satisfy_def alw_def lift_def
  by (auto simp: le_Suc_eq less_Suc_eq)

unbundle no trace_syntax

end
