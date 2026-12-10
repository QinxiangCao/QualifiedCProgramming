theory P014_1765E_exchange_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

text \<open>Source: Rocq/examples/LLM_bench/Codeforces/examples_shard09/P014_1765E_exchange_lib.v.
The result is the minimum number of quests among all legal finite exchange traces.\<close>

definition ExchangeStep :: "int \<Rightarrow> int \<Rightarrow> (int * int) \<Rightarrow> (int * int) \<Rightarrow> bool" where
  "ExchangeStep a b s1 s2 \<longleftrightarrow>
    (case s1 of (g,x) \<Rightarrow> case s2 of (g',x') \<Rightarrow>
      (g \<ge> 1 \<and> g' = g - 1 \<and> x' = x + a) \<or>
      (x \<ge> b \<and> g' = g + 1 \<and> x' = x - b))"

definition ReachesSilver :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ReachesSilver n a b q \<longleftrightarrow> (\<exists>states :: (int * int) list.
    states \<noteq> [] \<and> Znth 0 states (0,0) = (q,0) \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength states - 1 \<longrightarrow>
      ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))) \<and>
    (case Znth (Zlength states - 1) states (0,0) of (g,x) \<Rightarrow> g \<ge> 0 \<and> x \<ge> n))"

definition Pre :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Pre n a b \<longleftrightarrow> True"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec n a b out \<longleftrightarrow> MaxMin.min_value_of_subset (\<le>)
    (\<lambda>q. q \<ge> 0 \<and> ReachesSilver n a b q) (\<lambda>x. x) out"

lemma exchange_prepend_steps__exchange_minimum:
  assumes "states \<noteq> []" "Znth 0 states (0,0) = s2"
    "ExchangeStep a b s1 s2"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states - 1 \<longrightarrow>
      ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))"
  shows "\<forall>i. 0 \<le> i \<and> i < Zlength (s1 # states) - 1 \<longrightarrow>
      ExchangeStep a b (Znth i (s1 # states) (0,0)) (Znth (i+1) (s1 # states) (0,0))"
proof (intro allI impI)
  fix i :: int
  assume h: "0 \<le> i \<and> i < Zlength (s1 # states) - 1"
  show "ExchangeStep a b (Znth i (s1 # states) (0,0)) (Znth (i+1) (s1 # states) (0,0))"
  proof (cases "i=0")
    case True
    then show ?thesis using assms(2,3) by (simp add: Znth0_cons Znth_cons)
  next
    case False
    have pos: "0<i" using h False by linarith
    have pos1: "0<i+1" using pos by linarith
    have range: "0 \<le> i-1 \<and> i-1 < Zlength states - 1" using h pos by simp
    show ?thesis using assms(4)[rule_format, OF range]
      by (simp add: Znth_cons[OF pos] Znth_cons[OF pos1])
  qed
qed

lemma exchange_prepend_last__exchange_minimum:
  assumes "states \<noteq> []"
  shows "Znth (Zlength (s # states)-1) (s # states) (0,0) =
    Znth (Zlength states-1) states (0,0)"
  using assms by (cases states) (simp_all add: Znth_cons)

lemma exchange_sell_path__exchange_minimum:
  "\<exists>states :: (int * int) list. states \<noteq> [] \<and>
    Znth 0 states (0,0) = (int k,x) \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow>
      ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))) \<and>
    Znth (Zlength states-1) states (0,0) = (0,x+a*int k)"
proof (induction k arbitrary: x)
  case 0
  show ?case by (rule exI[of _ "[(0,x)]"]) (auto simp: Znth0_cons)
next
  case (Suc k)
  obtain states where h: "states \<noteq> []" "Znth 0 states (0,0) = (int k,x+a)"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))"
    "Znth (Zlength states-1) states (0,0) = (0,x+a+a*int k)"
    using Suc.IH[of "x+a"] by blast
  have step: "ExchangeStep a b (int (Suc k),x) (int k,x+a)"
    by (simp add: ExchangeStep_def)
  have steps: "\<forall>i. 0 \<le> i \<and> i < Zlength ((int (Suc k),x)#states)-1 \<longrightarrow>
    ExchangeStep a b (Znth i ((int (Suc k),x)#states) (0,0)) (Znth (i+1) ((int (Suc k),x)#states) (0,0))"
    by (rule exchange_prepend_steps__exchange_minimum[OF h(1,2) step h(3)])
  have last: "Znth (Zlength ((int (Suc k),x)#states)-1) ((int (Suc k),x)#states) (0,0) = (0,x+a*int (Suc k))"
    using exchange_prepend_last__exchange_minimum[OF h(1), of "(int (Suc k),x)"] h(4)
    by (simp add: algebra_simps)
  show ?case
    by (rule exI[of _ "(int (Suc k),x)#states"])
       (use steps last in \<open>simp add: Znth0_cons\<close>)
qed

lemma exchange_sell_trace__exchange_minimum:
  assumes "1 \<le> a" "0 \<le> q" "n \<le> a*q"
  shows "ReachesSilver n a b q"
proof -
  obtain states where h: "states \<noteq> []" "Znth 0 states (0,0) = (q,0)"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))"
    "Znth (Zlength states-1) states (0,0) = (0,a*q)"
    using exchange_sell_path__exchange_minimum[of "nat q" 0 a b] assms(2) by auto
  show ?thesis unfolding ReachesSilver_def using h assms(3) by auto
qed

lemma exchange_path_potential__exchange_minimum:
  assumes "0 \<le> a" "a \<le> b" "states \<noteq> []" "Znth 0 states (0,0) = start"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))"
    "Znth (Zlength states-1) states (0,0) = final"
  shows "a*fst final + snd final \<le> a*fst start + snd start"
  using assms
proof (induction states arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons s rest)
  show ?case
  proof (cases rest)
    case Nil
    then show ?thesis using Cons.prems by (simp add: Znth0_cons)
  next
    case (Cons t ts)
    have first: "ExchangeStep a b s t"
      using \<open>\<forall>i. 0 \<le> i \<and> i < Zlength (s#rest)-1 \<longrightarrow> _\<close>[rule_format, of 0]
      by (simp add: Cons Znth0_cons Znth_cons)
    have tail: "\<forall>i. 0 \<le> i \<and> i < Zlength rest-1 \<longrightarrow> ExchangeStep a b (Znth i rest (0,0)) (Znth (i+1) rest (0,0))"
    proof (intro allI impI)
      fix i :: int
      assume range: "0 \<le> i \<and> i < Zlength rest-1"
      have "ExchangeStep a b (Znth (i+1) (s#rest) (0,0)) (Znth (i+1+1) (s#rest) (0,0))"
        using Cons.prems(5)[rule_format, of "i+1"] range by simp
      then show "ExchangeStep a b (Znth i rest (0,0)) (Znth (i+1) rest (0,0))"
        using range by (simp add: Znth_cons add.commute)
    qed
    have bound: "a*fst final+snd final \<le> a*fst t+snd t"
      by (rule Cons.IH[OF Cons.prems(1,2) _ _ tail])
         (use Cons Cons.prems(6) exchange_prepend_last__exchange_minimum[of rest s] in \<open>auto simp: Znth0_cons\<close>)
    have one: "a*fst t+snd t \<le> a*fst s+snd s"
      using first Cons.prems(2) by (cases s; cases t; auto simp: ExchangeStep_def algebra_simps)
    show ?thesis using bound one Cons.prems(4) by (simp add: Znth0_cons)
  qed
qed

lemma exchange_nonprofitable_lower_bound__exchange_minimum:
  assumes "0 \<le> a" "a \<le> b" "ReachesSilver n a b q"
  shows "n \<le> a*q"
proof -
  obtain states where hs: "states \<noteq> []" "Znth 0 states (0,0) = (q,0)"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))"
    "case Znth (Zlength states-1) states (0,0) of (g,x) \<Rightarrow> 0 \<le> g \<and> n \<le> x"
    using assms(3) unfolding ReachesSilver_def by (elim exE conjE) assumption
  obtain g x where last: "Znth (Zlength states-1) states (0,0) = (g,x)" by (cases "Znth (Zlength states-1) states (0,0)") auto
  have gx: "0 \<le> g" "n \<le> x" using hs(4) last by simp_all
  have "a*g+x \<le> a*q" using exchange_path_potential__exchange_minimum[OF assms(1,2) hs(1,2,3) last] by simp
  moreover have "0 \<le> a*g" using assms(1) gx(1) by (rule mult_nonneg_nonneg)
  ultimately show ?thesis using gx(2) by linarith
qed

lemma exchange_cycle_path__exchange_minimum:
  assumes "b \<le> x" "b \<le> a"
  shows "\<exists>states :: (int * int) list. states \<noteq> [] \<and>
    Znth 0 states (0,0) = (0,x) \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))) \<and>
    Znth (Zlength states-1) states (0,0) = (0,x+int k*(a-b))"
  using assms
proof (induction k arbitrary: x)
  case 0
  show ?case by (rule exI[of _ "[(0,x)]"]) (auto simp: Znth0_cons)
next
  case (Suc k)
  have xb: "b \<le> x-b+a" using Suc.prems by linarith
  obtain states where h: "states \<noteq> []" "Znth 0 states (0,0) = (0,x-b+a)"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))"
    "Znth (Zlength states-1) states (0,0) = (0,x-b+a+int k*(a-b))"
    using Suc.IH[OF xb Suc.prems(2)] by blast
  have sell: "ExchangeStep a b (1,x-b) (0,x-b+a)" by (simp add: ExchangeStep_def)
  have buy: "ExchangeStep a b (0,x) (1,x-b)" using Suc.prems by (simp add: ExchangeStep_def)
  have inner: "\<forall>i. 0 \<le> i \<and> i < Zlength ((1,x-b)#states)-1 \<longrightarrow> ExchangeStep a b (Znth i ((1,x-b)#states) (0,0)) (Znth (i+1) ((1,x-b)#states) (0,0))"
    using exchange_prepend_steps__exchange_minimum[OF h(1,2) sell h(3)] .
  have steps: "\<forall>i. 0 \<le> i \<and> i < Zlength ((0,x)#(1,x-b)#states)-1 \<longrightarrow> ExchangeStep a b (Znth i ((0,x)#(1,x-b)#states) (0,0)) (Znth (i+1) ((0,x)#(1,x-b)#states) (0,0))"
    by (rule exchange_prepend_steps__exchange_minimum[OF _ _ buy inner]) (simp_all add: Znth0_cons)
  have last: "Znth (Zlength ((0,x)#(1,x-b)#states)-1) ((0,x)#(1,x-b)#states) (0,0) = (0,x+int (Suc k)*(a-b))"
  proof -
    have outer: "Znth (Zlength ((0,x)#(1,x-b)#states)-1) ((0,x)#(1,x-b)#states) (0,0) =
      Znth (Zlength ((1,x-b)#states)-1) ((1,x-b)#states) (0,0)"
      by (rule exchange_prepend_last__exchange_minimum) simp
    have innerlast: "Znth (Zlength ((1,x-b)#states)-1) ((1,x-b)#states) (0,0) = Znth (Zlength states-1) states (0,0)"
      by (rule exchange_prepend_last__exchange_minimum[OF h(1)])
    show ?thesis using outer innerlast h(4) by (simp add: algebra_simps)
  qed
  show ?case by (rule exI[of _ "(0,x)#(1,x-b)#states"])
    (use steps last in \<open>simp add: Znth0_cons\<close>)
qed

lemma exchange_profitable_one_reachable__exchange_minimum:
  assumes "a>b" "b\<ge>1" "n\<ge>1"
  shows "ReachesSilver n a b 1"
proof -
  obtain states where h: "states \<noteq> []" "Znth 0 states (0,0) = (0,a)"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))"
    "Znth (Zlength states-1) states (0,0) = (0,a+n*(a-b))"
    using exchange_cycle_path__exchange_minimum[of b a a "nat n"] assms by auto
  have step: "ExchangeStep a b (1,0) (0,a)" by (simp add: ExchangeStep_def)
  have gain: "1 \<le> a-b" using assms(1) by linarith
  have n0: "0 \<le> n" using assms(3) by linarith
  have mul: "n*1 \<le> n*(a-b)" by (rule mult_left_mono[OF gain n0])
  have cover: "n \<le> a+n*(a-b)" using mul assms(1,2) by linarith
  have steps: "\<forall>i. 0 \<le> i \<and> i < Zlength ((1,0)#states)-1 \<longrightarrow> ExchangeStep a b (Znth i ((1,0)#states) (0,0)) (Znth (i+1) ((1,0)#states) (0,0))"
    by (rule exchange_prepend_steps__exchange_minimum[OF h(1,2) step h(3)])
  have last: "Znth (Zlength ((1,0)#states)-1) ((1,0)#states) (0,0) = (0,a+n*(a-b))"
    using exchange_prepend_last__exchange_minimum[OF h(1), of "(1,0)"] h(4) by simp
  show ?thesis unfolding ReachesSilver_def by (rule exI[of _ "(1,0)#states"])
    (use steps last cover in \<open>simp add: Znth0_cons\<close>)
qed

lemma exchange_zero_unreachable__exchange_minimum:
  assumes "b\<ge>1" "n\<ge>1"
  shows "\<not> ReachesSilver n a b 0"
proof
  assume "ReachesSilver n a b 0"
  then obtain states where h: "states \<noteq> []" "Znth 0 states (0,0) = (0,0)"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> ExchangeStep a b (Znth i states (0,0)) (Znth (i+1) states (0,0))"
    "case Znth (Zlength states-1) states (0,0) of (g,x) \<Rightarrow> g\<ge>0 \<and> x\<ge>n"
    unfolding ReachesSilver_def by (elim exE conjE) assumption
  obtain rest where eq: "states=(0,0)#rest" using h(1,2) by (cases states) (auto simp: Znth0_cons)
  show False
  proof (cases rest)
    case Nil
    then show False using h(4) eq assms by (simp add: Znth0_cons)
  next
    case (Cons t ts)
    have "ExchangeStep a b (0,0) t" using h(3)[rule_format, of 0]
      by (simp add: eq Cons Znth0_cons Znth_cons)
    then show False using assms by (cases t) (auto simp: ExchangeStep_def)
  qed
qed

lemma exchange_nonprofitable_spec__exchange_minimum:
  assumes "1\<le>n" "1\<le>a" "a\<le>b"
  shows "Spec n a b ((n+a-1) div a)"
proof -
  let ?q = "(n+a-1) div a"
  have q0: "0\<le>?q" using assms by (simp add: pos_imp_zdiv_nonneg_iff)
  have rem: "(n+a-1) mod a < a" using assms by simp
  have eq: "(n+a-1) div a * a + (n+a-1) mod a = n+a-1" by simp
  have cover0: "n\<le>?q*a" using rem eq by linarith
  have cover: "n\<le>a*?q" using cover0 by (simp only: mult.commute)
  have reach: "ReachesSilver n a b ?q" by (rule exchange_sell_trace__exchange_minimum[OF assms(2) q0 cover])
  have lower: "\<And>q. 0\<le>q \<and> ReachesSilver n a b q \<Longrightarrow> ?q\<le>q"
  proof -
    fix q assume h: "0\<le>q \<and> ReachesSilver n a b q"
    have bound: "n\<le>a*q" using exchange_nonprofitable_lower_bound__exchange_minimum[of a b n q] assms h by auto
    have bound': "n \<le> q*a" using bound by (simp only: mult.commute)
    have upper: "n+a-1 < q*a+a" using bound' by linarith
    have "n+a-1 < (q+1)*a" using upper by (simp add: algebra_simps)
    moreover have "0 \<le> (n+a-1) mod a" using assms by simp
    ultimately have prod: "?q*a < (q+1)*a" using eq by linarith
    have "?q < q+1" using prod assms(2) by (simp add: mult_less_cancel_right_pos)
    then show "?q\<le>q" by linarith
  qed
  show ?thesis unfolding Spec_def MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
    using q0 reach lower by auto
qed

lemma exchange_profitable_spec__exchange_minimum:
  assumes "a>b" "b\<ge>1" "n\<ge>1"
  shows "Spec n a b 1"
proof -
  have reach: "ReachesSilver n a b 1" by (rule exchange_profitable_one_reachable__exchange_minimum[OF assms])
  have lower: "\<And>q. 0\<le>q \<and> ReachesSilver n a b q \<Longrightarrow> 1\<le>q"
  proof -
    fix q assume h: "0\<le>q \<and> ReachesSilver n a b q"
    have zero: "\<not> ReachesSilver n a b 0"
      by (rule exchange_zero_unreachable__exchange_minimum[OF assms(2,3)])
    have "q \<noteq> 0" using h zero by auto
    then show "1\<le>q" using h by linarith
  qed
  show ?thesis unfolding Spec_def MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
    using reach lower by auto
qed

end
