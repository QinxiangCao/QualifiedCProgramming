theory Mem
  imports "Proper_Support.Proper_Relations" AUXLib.Feq AUXLib.ListLib
begin

unbundle proper_relation_syntax


type_synonym addr = int

definition addr_eqb :: "addr \<Rightarrow> addr \<Rightarrow> bool" where
  "addr_eqb x y \<longleftrightarrow> x = y"

definition addr_dec :: "addr \<Rightarrow> addr \<Rightarrow> bool" where
  "addr_dec x y \<longleftrightarrow> x = y"

lemma addr_eqb_eq: "addr_eqb p1 p2 \<longleftrightarrow> p1 = p2"
  by (simp add: addr_eqb_def)

lemma addr_eqb_neq: "(\<not> addr_eqb p1 p2) \<longleftrightarrow> p1 \<noteq> p2"
  by (simp add: addr_eqb_def)

lemma addr_eqb_refl [simp]: "addr_eqb p p"
  by (simp add: addr_eqb_def)

context
begin

private lemma addr_destruct_cases:
  fixes P :: "bool \<Rightarrow> bool"
  assumes yes: "x = y \<Longrightarrow> P True"
    and no: "x \<noteq> y \<Longrightarrow> P False"
  shows "P (addr_eqb x y)"
proof (cases "x=y")
  case True
  have b: "addr_eqb x y = True" using True by (simp add: addr_eqb_def)
  show ?thesis unfolding b by (rule yes[OF True])
next
  case False
  have b: "addr_eqb x y = False" using False by (simp add: addr_eqb_def)
  show ?thesis unfolding b by (rule no[OF False])
qed

ML_file "Support/Mem_Automation.ML"

method_setup qcp_addr_destruct = \<open>
  Args.term -- Args.term >> (fn (x,y) => fn ctxt =>
    SIMPLE_METHOD' (QCP_Mem_Automation.addr_destruct @{thm addr_destruct_cases} ctxt x y))
\<close>

method addr_destruct for x y :: addr =
  (qcp_addr_destruct x y)

end

type_synonym byte = int

definition byte_eqb :: "byte \<Rightarrow> byte \<Rightarrow> bool" where
  "byte_eqb x y \<longleftrightarrow> x = y"

datatype (plugins del: "quickcheck") mem_var = Noperm | Noninit | "value" byte

fun mem_var_eqb :: "mem_var \<Rightarrow> mem_var \<Rightarrow> bool" where
  "mem_var_eqb Noperm Noperm = True"
| "mem_var_eqb Noninit Noninit = True"
| "mem_var_eqb (value x) (value y) = byte_eqb x y"
| "mem_var_eqb _ _ = False"

type_synonym mem = "addr \<Rightarrow> mem_var"

definition empty_mem :: mem where
  "empty_mem = (\<lambda>_. Noperm)"

definition single_byte_mem :: "addr \<Rightarrow> byte \<Rightarrow> mem" where
  "single_byte_mem p n = (\<lambda>p'. if p' = p then value n else Noperm)"

definition single_Noninit_mem :: "addr \<Rightarrow> mem" where
  "single_Noninit_mem p = (\<lambda>p'. if p' = p then Noninit else Noperm)"

definition mem_byte_update :: "mem \<Rightarrow> addr \<Rightarrow> byte \<Rightarrow> mem" where
  "mem_byte_update m p n = (\<lambda>p'. if p' = p then value n else m p')"

definition mem_noninit_update :: "mem \<Rightarrow> addr \<Rightarrow> mem" where
  "mem_noninit_update m p = (\<lambda>p'. if p' = p then Noninit else m p')"

definition mem_remove :: "mem \<Rightarrow> addr \<Rightarrow> mem" where
  "mem_remove m p = (\<lambda>p'. if p' = p then Noperm else m p')"

fun mem_update_list :: "mem \<Rightarrow> addr list \<Rightarrow> byte option list \<Rightarrow> mem" where
  "mem_update_list m (p # ps) (Some n # ns) = mem_byte_update (mem_update_list m ps ns) p n"
| "mem_update_list m (p # ps) (None # ns) = mem_noninit_update (mem_update_list m ps ns) p"
| "mem_update_list m _ _ = m"

fun Z_seq_nat :: "int \<Rightarrow> nat \<Rightarrow> int list" where
  "Z_seq_nat p 0 = []"
| "Z_seq_nat p (Suc n) = p # Z_seq_nat (p + 1) n"

definition Z_seq :: "int \<Rightarrow> int \<Rightarrow> int list" where
  "Z_seq p n = Z_seq_nat p (nat n)"

definition mem_update_N :: "mem \<Rightarrow> addr \<Rightarrow> byte \<Rightarrow> int \<Rightarrow> mem" where
  "mem_update_N m p v n = mem_update_list m (Z_seq p n) (replicate (nat n) (Some v))"

definition mem_empty :: "mem \<Rightarrow> bool" where
  "mem_empty m \<longleftrightarrow> (\<forall>p. m p = Noperm)"

definition mem_single :: "mem \<Rightarrow> addr \<Rightarrow> byte \<Rightarrow> bool" where
  "mem_single m p n \<longleftrightarrow>
    (m p = value n \<and> (\<forall>p'. p' \<noteq> p \<longrightarrow> m p' = Noperm))"

inductive cell_join :: "mem_var \<Rightarrow> mem_var \<Rightarrow> mem_var \<Rightarrow> bool" where
  left_empty: "cell_join Noperm x x"
| right_empty: "cell_join x Noperm x"

definition mem_join :: "mem \<Rightarrow> mem \<Rightarrow> mem \<Rightarrow> bool" where
  "mem_join m1 m2 m \<longleftrightarrow> (\<forall>p. cell_join (m1 p) (m2 p) (m p))"

lemma mem_join_congr:
  "Proper (f_eq \<Rightarrow>\<^sub>r (f_eq \<Rightarrow>\<^sub>r (f_eq \<Rightarrow>\<^sub>r (\<longleftrightarrow>)))) mem_join"
  by (simp add: Proper_def respectful_def f_eq_iff_eq)

definition mem_incl :: "mem \<Rightarrow> mem \<Rightarrow> bool" where
  "mem_incl m1 m2 \<longleftrightarrow> (\<forall>p. m1 p \<noteq> Noperm \<longrightarrow> m2 p = m1 p)"

lemma cell_join_comm:
  "cell_join a b c \<Longrightarrow> cell_join b a c"
  by (erule cell_join.cases; auto intro: cell_join.intros)

lemma cell_join_assoc:
  "cell_join a b ab \<Longrightarrow> cell_join ab c abc \<Longrightarrow>
   \<exists>bc. cell_join b c bc \<and> cell_join a bc abc"
  by (erule cell_join.cases; auto elim: cell_join.cases intro: cell_join.intros)

lemma cell_join_assoc1:
  "cell_join b c bc \<Longrightarrow> cell_join a bc abc \<Longrightarrow>
   \<exists>ab. cell_join a b ab \<and> cell_join ab c abc"
  by (erule cell_join.cases; auto elim: cell_join.cases intro: cell_join.intros)

lemma cell_join_right_emptyD:
  "cell_join a Noperm c \<Longrightarrow> c = a"
  by (erule cell_join.cases; simp)

lemma cell_join_nonempty_conflict:
  "cell_join a b c \<Longrightarrow> a \<noteq> Noperm \<Longrightarrow> b \<noteq> Noperm \<Longrightarrow> False"
  by (erule cell_join.cases; simp)

lemma cell_join_result_unique:
  "cell_join a b c \<Longrightarrow> cell_join a b c' \<Longrightarrow> c = c'"
  by (erule cell_join.cases; erule cell_join.cases; simp_all)

lemma cell_join_left_unique:
  "cell_join a b c \<Longrightarrow> cell_join a' b c \<Longrightarrow> a = a'"
  by (erule cell_join.cases; erule cell_join.cases; simp_all)

lemma mem_join_nonempty_conflict:
  "mem_join a b c \<Longrightarrow> a p \<noteq> Noperm \<Longrightarrow> b p \<noteq> Noperm \<Longrightarrow> False"
  unfolding mem_join_def using cell_join_nonempty_conflict by blast

lemma empty_mem_empty [simp]: "mem_empty empty_mem"
  by (simp add: mem_empty_def empty_mem_def)

lemma mem_empty_iff: "mem_empty m \<longleftrightarrow> m = empty_mem"
  by (auto simp: mem_empty_def empty_mem_def intro: ext)

lemma mem_empty_IS_empty_mem:
  "mem_empty m \<Longrightarrow> f_eq m empty_mem"
  by (simp add: mem_empty_iff f_eq_iff_eq)

lemma single_mem_single: "mem_single (single_byte_mem p n) p n"
  by (auto simp: mem_single_def single_byte_mem_def)

lemma mem_join_comm:
  "mem_join m1 m2 m \<Longrightarrow> mem_join m2 m1 m"
  unfolding mem_join_def using cell_join_comm by blast

lemma mem_join_assoc1:
  assumes "mem_join b c bc" "mem_join a bc abc"
  shows "\<exists>ab. mem_join a b ab \<and> mem_join ab c abc"
proof -
  have "\<forall>p. \<exists>x. cell_join (a p) (b p) x \<and> cell_join x (c p) (abc p)"
    using assms cell_join_assoc1 unfolding mem_join_def by blast
  then obtain f where
    "\<forall>p. cell_join (a p) (b p) (f p) \<and> cell_join (f p) (c p) (abc p)"
    by (metis choice)
  then show ?thesis
    unfolding mem_join_def by blast
qed

lemma mem_join_assoc2:
  assumes "mem_join a b ab" "mem_join ab c abc"
  shows "\<exists>bc. mem_join b c bc \<and> mem_join a bc abc"
proof -
  have "\<forall>p. \<exists>x. cell_join (b p) (c p) x \<and> cell_join (a p) x (abc p)"
    using assms cell_join_assoc unfolding mem_join_def by blast
  then obtain f where
    "\<forall>p. cell_join (b p) (c p) (f p) \<and> cell_join (a p) (f p) (abc p)"
    by (metis choice)
  then show ?thesis
    unfolding mem_join_def by blast
qed


lemma mem_join_emp1 [simp]: "mem_join empty_mem m m"
  by (simp add: mem_join_def empty_mem_def cell_join.left_empty)

lemma mem_join_emp2 [simp]: "mem_join m empty_mem m"
  by (simp add: mem_join_def empty_mem_def cell_join.right_empty)

lemma mem_join_unit_spec:
  assumes hu: "mem_empty u" and hj: "mem_join m u r"
  shows "m = r"
proof (rule ext)
  fix p
  from hu have "u p = Noperm"
    unfolding mem_empty_def by blast
  moreover from hj have "cell_join (m p) (u p) (r p)"
    unfolding mem_join_def by blast
  ultimately have "cell_join (m p) Noperm (r p)" by simp
  then have "r p = m p" by (rule cell_join_right_emptyD)
  then show "m p = r p" by simp
qed

lemma mem_join_assoc:
  "mem_join a b ab \<Longrightarrow> mem_join ab c abc \<Longrightarrow>
   \<exists>bc. mem_join b c bc \<and> mem_join a bc abc"
  by (rule mem_join_assoc2)

lemma mem_join_eq_inv1:
  assumes e2: "f_eq m2 m2'" and er: "f_eq m m'"
    and j: "mem_join m1 m2 m" and j': "mem_join m1' m2' m'"
  shows "f_eq m1 m1'"
proof -
  have e2': "m2 = m2'" using e2 by (simp add: f_eq_iff_eq)
  have er': "m = m'" using er by (simp add: f_eq_iff_eq)
  show ?thesis unfolding f_eq_def f_eq_dep_def
  proof
  fix p
  have c: "cell_join (m1 p) (m2 p) (m p)" using j unfolding mem_join_def by blast
  have c': "cell_join (m1' p) (m2 p) (m p)"
    using j' e2' er' unfolding mem_join_def by blast
  show "m1 p = m1' p" by (rule cell_join_left_unique[OF c c'])
  qed
qed

lemma mem_join_eq_inv2:
  assumes e1: "f_eq m1 m1'" and er: "f_eq m m'"
    and j: "mem_join m1 m2 m" and j': "mem_join m1' m2' m'"
  shows "f_eq m2 m2'"
  by (rule mem_join_eq_inv1[OF e1 er mem_join_comm[OF j] mem_join_comm[OF j']])

lemma single_byte_mem_at [simp]: "single_byte_mem p n p = value n"
  by (simp add: single_byte_mem_def)

lemma single_Noninit_mem_at [simp]: "single_Noninit_mem p p = Noninit"
  by (simp add: single_Noninit_mem_def)

lemma incompatible_same_address:
  "\<not> mem_join (single_Noninit_mem p) (single_Noninit_mem p) m"
  unfolding mem_join_def
  by (auto elim!: cell_join.cases simp: single_Noninit_mem_def)

lemma mem_join_None1:
  "mem_join m1 m2 m \<Longrightarrow> m1 p = Noperm \<Longrightarrow> m p = m2 p"
  unfolding mem_join_def
  by (auto elim!: cell_join.cases)

lemma mem_join_None2:
  "mem_join m1 m2 m \<Longrightarrow> m2 p = Noperm \<Longrightarrow> m p = m1 p"
  using mem_join_None1 mem_join_comm by blast

lemma mem_join_None3:
  assumes hj: "mem_join m1 m2 m" and hp: "m p = Noperm"
  shows "m1 p = Noperm \<and> m2 p = Noperm"
proof -
  from hj have c: "cell_join (m1 p) (m2 p) (m p)"
    unfolding mem_join_def by blast
  from c hp show ?thesis by (cases rule: cell_join.cases; auto)
qed

lemma mem_join_Some1:
  assumes hj: "mem_join m1 m2 m" and hp: "m1 p = Noninit"
  shows "m2 p = Noperm \<and> m p = Noninit"
proof -
  from hj have hcell: "cell_join (m1 p) (m2 p) (m p)"
    unfolding mem_join_def by blast
  from hcell hp have "cell_join Noninit (m2 p) (m p)" by simp
  then show ?thesis by (cases rule: cell_join.cases) auto
qed

lemma mem_join_Some2:
  "mem_join m1 m2 m \<Longrightarrow> m2 p = Noninit \<Longrightarrow>
   m1 p = Noperm \<and> m p = Noninit"
  using mem_join_Some1 mem_join_comm by blast

lemma mem_join_Some3:
  assumes hj: "mem_join m1 m2 m" and hp: "m1 p = value v"
  shows "m2 p = Noperm \<and> m p = value v"
proof -
  from hj have hcell: "cell_join (m1 p) (m2 p) (m p)"
    unfolding mem_join_def by blast
  from hcell hp have "cell_join (value v) (m2 p) (m p)" by simp
  then show ?thesis by (cases rule: cell_join.cases) auto
qed

lemma mem_join_Some4:
  "mem_join m1 m2 m \<Longrightarrow> m2 p = value v \<Longrightarrow>
   m1 p = Noperm \<and> m p = value v"
  using mem_join_Some3 mem_join_comm by blast

lemma mem_join_Some6:
  assumes hj: "mem_join m1 m2 m" and hp: "m p = value n"
  shows "(m1 p = value n \<and> m2 p = Noperm) \<or>
    (m1 p = Noperm \<and> m2 p = value n)"
proof -
  from hj have c: "cell_join (m1 p) (m2 p) (m p)"
    unfolding mem_join_def by blast
  from c hp show ?thesis by (cases rule: cell_join.cases; auto)
qed

lemma mem_join_Some5:
  assumes hj: "mem_join m1 m2 m" and hp: "m p = Noninit"
  shows "(m1 p = Noninit \<and> m2 p = Noperm) \<or>
    (m1 p = Noperm \<and> m2 p = Noninit)"
proof -
  from hj have c: "cell_join (m1 p) (m2 p) (m p)"
    unfolding mem_join_def by blast
  from c hp show ?thesis by (cases rule: cell_join.cases; auto)
qed

lemma mem_join_replace_left:
  assumes hj: "mem_join m1 m2 m" and none: "m2 p = Noperm"
    and left: "\<And>q. q \<noteq> p \<Longrightarrow> m1 q = m1' q"
    and at: "m' p = m1' p"
    and out: "\<And>q. q \<noteq> p \<Longrightarrow> m q = m' q"
  shows "mem_join m1' m2 m'"
  unfolding mem_join_def
proof
  fix q
  show "cell_join (m1' q) (m2 q) (m' q)"
  proof (cases "q = p")
    case True
    with none at show ?thesis by (simp add: cell_join.right_empty)
  next
    case False
    from hj have "cell_join (m1 q) (m2 q) (m q)" unfolding mem_join_def by blast
    with left[OF False] out[OF False] show ?thesis by simp
  qed
qed

lemma mem_join_update1:
  assumes "mem_join m1 m2 m" "m1 p = value n0"
    "\<And>q. q \<noteq> p \<Longrightarrow> m1 q = m1' q"
    "m' p = m1' p"
    "\<And>q. q \<noteq> p \<Longrightarrow> m q = m' q"
  shows "mem_join m1' m2 m'"
  by (rule mem_join_replace_left[OF assms(1) _ assms(3,4,5)];
      use mem_join_Some3[OF assms(1,2)] in blast)

lemma mem_join_update2:
  assumes "mem_join m1 m2 m" "m1 p = Noninit"
    "\<And>q. q \<noteq> p \<Longrightarrow> m1 q = m1' q"
    "m' p = m1' p"
    "\<And>q. q \<noteq> p \<Longrightarrow> m q = m' q"
  shows "mem_join m1' m2 m'"
  by (rule mem_join_replace_left[OF assms(1) _ assms(3,4,5)];
      use mem_join_Some1[OF assms(1,2)] in blast)

lemma mem_join_update_None1:
  assumes "mem_join m1 m2 m" "m p = Noperm"
    "\<And>q. q \<noteq> p \<Longrightarrow> m1 q = m1' q"
    "m' p = m1' p"
    "\<And>q. q \<noteq> p \<Longrightarrow> m q = m' q"
  shows "mem_join m1' m2 m'"
  by (rule mem_join_replace_left[OF assms(1) _ assms(3,4,5)];
      use mem_join_None3[OF assms(1,2)] in blast)

lemma mem_join_update_list:
  assumes hj: "mem_join m1 m2 m"
    and empty: "\<And>p. p \<in> set ps \<Longrightarrow> m p = Noperm"
    and inside: "\<And>p. p \<in> set ps \<Longrightarrow> m1' p = m' p"
    and left: "\<And>p. p \<notin> set ps \<Longrightarrow> m1 p = m1' p"
    and out: "\<And>p. p \<notin> set ps \<Longrightarrow> m p = m' p"
  shows "mem_join m1' m2 m'"
  unfolding mem_join_def
proof
  fix p
  show "cell_join (m1' p) (m2 p) (m' p)"
  proof (cases "p \<in> set ps")
    case True
    have none: "m2 p = Noperm" using mem_join_None3[OF hj empty[OF True]] by blast
    with inside[OF True] show ?thesis by (simp add: cell_join.right_empty)
  next
    case False
    from hj have "cell_join (m1 p) (m2 p) (m p)" unfolding mem_join_def by blast
    with left[OF False] out[OF False] show ?thesis by simp
  qed
qed

lemma mem_join_update_range:
  assumes hj: "mem_join m1 m2 m"
    and empty: "\<And>p. p1 \<le> p \<Longrightarrow> p < p2 \<Longrightarrow> m p = Noperm"
    and inside: "\<And>p. p1 \<le> p \<Longrightarrow> p < p2 \<Longrightarrow> m1' p = m' p"
    and left: "\<And>p. p < p1 \<or> p2 \<le> p \<Longrightarrow> m1 p = m1' p"
    and out: "\<And>p. p < p1 \<or> p2 \<le> p \<Longrightarrow> m p = m' p"
  shows "mem_join m1' m2 m'"
  unfolding mem_join_def
proof
  fix p
  show "cell_join (m1' p) (m2 p) (m' p)"
  proof (cases "p1 \<le> p \<and> p < p2")
    case True
    then have lo: "p1 \<le> p" and hi: "p < p2" by auto
    have none: "m2 p = Noperm"
      using mem_join_None3[OF hj empty[OF lo hi]] by blast
    with inside[OF lo hi] show ?thesis by (simp add: cell_join.right_empty)
  next
    case False
    have outside: "p < p1 \<or> p2 \<le> p" using False by linarith
    from hj have "cell_join (m1 p) (m2 p) (m p)" unfolding mem_join_def by blast
    with left[OF outside] out[OF outside] show ?thesis by simp
  qed
qed

lemma mem_join_incl_l:
  "mem_join m1 m2 m \<Longrightarrow> mem_incl m1 m"
  unfolding mem_join_def mem_incl_def
  by (auto elim!: cell_join.cases)

lemma mem_join_incl_r:
  "mem_join m1 m2 m \<Longrightarrow> mem_incl m2 m"
  by (meson mem_join_comm mem_join_incl_l)

lemma mem_update_seq_in_nat:
  assumes "p \<le> p'" "p' < p + int n"
  shows "mem_update_list m (Z_seq_nat p n) (replicate n (Some v)) p' = value v"
  using assms
proof (induction n arbitrary: p)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "p' = p")
    case True
    then show ?thesis by (simp add: mem_byte_update_def)
  next
    case False
    have lo: "p + 1 \<le> p'" using Suc.prems(1) False by linarith
    have hi: "p' < (p + 1) + int n" using Suc.prems(2) by simp
    have tail: "mem_update_list m (Z_seq_nat (p + 1) n)
        (replicate n (Some v)) p' = value v"
      by (rule Suc.IH[OF lo hi])
    with False show ?thesis by (simp add: mem_byte_update_def)
  qed
qed

lemma mem_update_seq_notin_nat:
  assumes "p' < p \<or> p + int n \<le> p'"
  shows "mem_update_list m (Z_seq_nat p n) (replicate n (Some v)) p' = m p'"
  using assms
proof (induction n arbitrary: p)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have neq: "p' \<noteq> p" using Suc.prems by auto
  have outside: "p' < p + 1 \<or> (p + 1) + int n \<le> p'"
    using Suc.prems neq by auto
  have tail: "mem_update_list m (Z_seq_nat (p + 1) n)
      (replicate n (Some v)) p' = m p'"
    by (rule Suc.IH[OF outside])
  with neq show ?case by (simp add: mem_byte_update_def)
qed

lemma mem_update_N_in:
  assumes "p \<le> p'" "p' < p + n"
  shows "mem_update_N m p v n p' = value v"
proof -
  have nonnegative: "0 \<le> n" using assms by linarith
  have cast: "int (nat n) = n" using nonnegative by simp
  show ?thesis
    unfolding mem_update_N_def Z_seq_def
    by (rule mem_update_seq_in_nat; use assms cast in linarith)
qed

lemma mem_update_N_notin:
  assumes "p' < p \<or> p + n \<le> p'"
  shows "mem_update_N m p v n p' = m p'"
proof (cases "0 \<le> n")
  case True
  have cast: "int (nat n) = n" using True by simp
  show ?thesis
    unfolding mem_update_N_def Z_seq_def
    by (rule mem_update_seq_notin_nat; use assms cast in linarith)
next
  case False
  then have "nat n = 0" by simp
  then show ?thesis by (simp add: mem_update_N_def Z_seq_def)
qed

method_setup qcp_my_destruct = \<open>
  (Scan.lift (Args.$$$ "H" -- Args.colon) |-- Attrib.thm) >>
    (fn fact => fn ctxt => SIMPLE_METHOD' (QCP_Mem_Automation.destruct_selected fact ctxt))
\<close>

method my_destruct uses H = (qcp_my_destruct H: H)

lemma single_mem_get_eq: "single_byte_mem x v x = value v"
  by (simp add: single_byte_mem_def)

lemma single_mem_get_neq:
  "x \<noteq> y \<Longrightarrow> single_byte_mem x v y \<noteq> value v"
  by (simp add: single_byte_mem_def)

lemma mem_join_emp: "mem_join empty_mem empty_mem empty_mem"
  by (rule mem_join_emp1)

lemma mem_empty_IS_empty_mem': "mem_empty m \<Longrightarrow> m = empty_mem"
  by (simp add: mem_empty_iff)

lemma mem_join_emp_l:
  "mem_join empty_mem m m1 \<Longrightarrow> m1 = m"
proof (rule ext)
  fix p
  assume h: "mem_join empty_mem m m1"
  show "m1 p = m p" using mem_join_None1[OF h, of p]
    by (simp add: empty_mem_def)
qed

lemma mem_join_emp_r:
  "mem_join m empty_mem m1 \<Longrightarrow> m1 = m"
  using mem_join_emp_l mem_join_comm by blast

lemma mem_join_eq:
  assumes h: "mem_join m1 m2 m" and h': "mem_join m1 m2 m'"
  shows "m = m'"
proof (rule ext)
  fix p
  have c: "cell_join (m1 p) (m2 p) (m p)" using h unfolding mem_join_def by blast
  have c': "cell_join (m1 p) (m2 p) (m' p)" using h' unfolding mem_join_def by blast
  show "m p = m' p" by (rule cell_join_result_unique[OF c c'])
qed

lemma mem_join_eq_l:
  "mem_join m1 m2 m \<Longrightarrow> mem_join m1' m2 m \<Longrightarrow> m1 = m1'"
proof -
  assume h: "mem_join m1 m2 m" and h': "mem_join m1' m2 m"
  have "f_eq m1 m1'"
    by (rule mem_join_eq_inv1[OF f_eq_refl f_eq_refl h h'])
  then show "m1 = m1'" by (simp add: f_eq_iff_eq)
qed

lemma mem_join_eq_r:
  "mem_join m1 m2 m \<Longrightarrow> mem_join m1 m2' m \<Longrightarrow> m2 = m2'"
proof -
  assume h: "mem_join m1 m2 m" and h': "mem_join m1 m2' m"
  have "f_eq m2 m2'"
    by (rule mem_join_eq_inv2[OF f_eq_refl f_eq_refl h h'])
  then show "m2 = m2'" by (simp add: f_eq_iff_eq)
qed

lemma mem_join_Some_eq_l:
  assumes "mem_join m1 m2 m3" "m1 x = value v1" "m3 x = value v2"
  shows "v2 = v1"
  using mem_join_Some3[OF assms(1,2)] assms(3) by auto

lemma mem_join_Some_eq_r:
  assumes "mem_join m1 m2 m3" "m2 x = value v1" "m3 x = value v2"
  shows "v2 = v1"
  using mem_join_Some_eq_l[OF mem_join_comm[OF assms(1)] assms(2) assms(3)] .

lemma mem_join_None:
  "mem_join m1 m2 m3 \<Longrightarrow> m3 x = Noperm \<Longrightarrow>
   m1 x = Noperm \<and> m2 x = Noperm"
  by (rule mem_join_None3)

lemma mem_update_eq [simp]: "mem_byte_update m p v p = value v"
  by (simp add: mem_byte_update_def)

lemma mem_update_neq:
  "q \<noteq> p \<Longrightarrow> mem_byte_update m p v q = m q"
  by (simp add: mem_byte_update_def)

lemma mem_update_single_eq:
  "mem_byte_update (single_byte_mem x v) x v0 = single_byte_mem x v0"
  by (rule ext; simp add: mem_byte_update_def single_byte_mem_def)

lemma mem_update_unfold:
  assumes "m' x = value v" "\<And>p'. p' \<noteq> x \<Longrightarrow> m p' = m' p'"
  shows "m' = mem_byte_update m x v"
proof (rule ext)
  fix p
  show "m' p = mem_byte_update m x v p"
  proof (cases "p = x")
    case True
    with assms(1) show ?thesis by (simp add: mem_byte_update_def)
  next
    case False
    have "m p = m' p" by (rule assms(2)[OF False])
    with False show ?thesis by (simp add: mem_byte_update_def)
  qed
qed

lemma right_noperm_of_left_owned:
  "mem_join m1 m2 m3 \<Longrightarrow> m1 x \<noteq> Noperm \<Longrightarrow> m2 x = Noperm"
  by (cases "m1 x"; auto dest: mem_join_Some1 mem_join_Some3)

lemma mem_join_mem_update_l:
  assumes "mem_join m1 m2 m3" "m1 x \<noteq> Noperm"
  shows "mem_join (mem_byte_update m1 x v) m2 (mem_byte_update m3 x v)"
  unfolding mem_join_def
proof
  fix p
  show "cell_join (mem_byte_update m1 x v p) (m2 p) (mem_byte_update m3 x v p)"
  proof (cases "p = x")
    case True
    have "m2 x = Noperm" by (rule right_noperm_of_left_owned[OF assms])
    with True show ?thesis by (simp add: mem_byte_update_def cell_join.right_empty)
  next
    case False
    from assms(1) show ?thesis unfolding mem_join_def
      by (simp add: mem_byte_update_def False)
  qed
qed

lemma mem_join_mem_update_l':
  assumes "mem_join m1 m2 m3" "m3 x = Noperm"
  shows "mem_join (mem_byte_update m1 x v) m2 (mem_byte_update m3 x v)"
proof -
  have "m2 x = Noperm" using mem_join_None3[OF assms] by blast
  show ?thesis unfolding mem_join_def
  proof
    fix p
    show "cell_join (mem_byte_update m1 x v p) (m2 p) (mem_byte_update m3 x v p)"
    proof (cases "p = x")
      case True
      with `m2 x = Noperm` show ?thesis
        by (simp add: mem_byte_update_def cell_join.right_empty)
    next
      case False
      from assms(1) show ?thesis unfolding mem_join_def
        by (simp add: mem_byte_update_def False)
    qed
  qed
qed

lemma mem_join_single_mem_update_l:
  assumes "m p = Noperm"
  shows "mem_join m (single_byte_mem p v) (mem_byte_update m p v)"
  unfolding mem_join_def
proof
  fix q
  show "cell_join (m q) (single_byte_mem p v q) (mem_byte_update m p v q)"
  proof (cases "q = p")
    case True
    with assms show ?thesis
      by (simp add: single_byte_mem_def mem_byte_update_def cell_join.left_empty)
  next
    case False
    then show ?thesis
      by (simp add: single_byte_mem_def mem_byte_update_def cell_join.right_empty)
  qed
qed

lemma mem_join_single_mem_remove_l:
  assumes "mem_join m (single_byte_mem p v) m1"
  shows "m = mem_remove m1 p"
proof (rule ext)
  fix q
  show "m q = mem_remove m1 p q"
  proof (cases "q = p")
    case True
    have right: "single_byte_mem p v p = value v" by (rule single_mem_get_eq)
    have "m p = Noperm" using mem_join_Some4[OF assms right] by blast
    with True show ?thesis by (simp add: mem_remove_def)
  next
    case False
    have right: "single_byte_mem p v q = Noperm"
      using False by (simp add: single_byte_mem_def)
    have "m1 q = m q" by (rule mem_join_None2[OF assms right])
    with False show ?thesis by (simp add: mem_remove_def)
  qed
qed

lemma mem_remove_eq [simp]: "mem_remove m p p = Noperm"
  by (simp add: mem_remove_def)

lemma mem_remove_neq:
  "q \<noteq> p \<Longrightarrow> mem_remove m p q = m q"
  by (simp add: mem_remove_def)

lemma mem_remove_unfold:
  assumes "m' x = Noperm" "\<And>p'. p' \<noteq> x \<Longrightarrow> m p' = m' p'"
  shows "m' = mem_remove m x"
proof (rule ext)
  fix p
  show "m' p = mem_remove m x p"
  proof (cases "p = x")
    case True
    with assms(1) show ?thesis by (simp add: mem_remove_def)
  next
    case False
    have "m p = m' p" by (rule assms(2)[OF False])
    with False show ?thesis by (simp add: mem_remove_def)
  qed
qed

lemma mem_join_mem_remove_l:
  assumes "mem_join m1 m2 m3" "m1 x \<noteq> Noperm"
  shows "mem_join (mem_remove m1 x) m2 (mem_remove m3 x)"
  unfolding mem_join_def
proof
  fix p
  show "cell_join (mem_remove m1 x p) (m2 p) (mem_remove m3 x p)"
  proof (cases "p = x")
    case True
    have "m2 x = Noperm" by (rule right_noperm_of_left_owned[OF assms])
    with True show ?thesis by (simp add: mem_remove_def cell_join.left_empty)
  next
    case False
    from assms(1) show ?thesis unfolding mem_join_def by (simp add: mem_remove_def False)
  qed
qed

definition disjoint :: "mem \<Rightarrow> mem \<Rightarrow> bool" where
  "disjoint m1 m2 \<longleftrightarrow> (\<forall>p. m1 p = Noperm \<or> m2 p = Noperm)"

fun merge_cell :: "mem_var \<Rightarrow> mem_var \<Rightarrow> mem_var" where
  "merge_cell (value b) _ = value b"
| "merge_cell Noninit (value b) = value b"
| "merge_cell Noninit _ = Noninit"
| "merge_cell Noperm x = x"

definition merge :: "mem \<Rightarrow> mem \<Rightarrow> mem" where
  "merge m1 m2 = (\<lambda>p. merge_cell (m1 p) (m2 p))"

fun minus_cell :: "mem_var \<Rightarrow> mem_var \<Rightarrow> mem_var" where
  "minus_cell (value b) Noperm = value b"
| "minus_cell Noninit Noperm = Noninit"
| "minus_cell _ _ = Noperm"

definition minus :: "mem \<Rightarrow> mem \<Rightarrow> mem" where
  "minus m1 m2 = (\<lambda>p. minus_cell (m1 p) (m2 p))"

definition sub :: "mem \<Rightarrow> mem \<Rightarrow> bool" where
  "sub m1 m2 \<longleftrightarrow> (\<forall>p. m1 p \<noteq> Noperm \<longrightarrow> m2 p = m1 p)"

lemma mem_get_single_mem_sub:
  assumes "m x = value v"
  shows "sub (single_byte_mem x v) m"
  unfolding sub_def
proof (intro allI impI)
  fix q
  assume owned: "single_byte_mem x v q \<noteq> Noperm"
  have "q = x"
  proof (rule ccontr)
    assume "q \<noteq> x"
    with owned show False by (simp add: single_byte_mem_def)
  qed
  with assms show "m q = single_byte_mem x v q"
    by (simp add: single_byte_mem_def)
qed

lemma disjoint_comm: "disjoint a b \<Longrightarrow> disjoint b a"
  by (auto simp: disjoint_def)

lemma disjoint_merge_mem_join:
  assumes hd: "disjoint a b"
  shows "mem_join a b (merge a b)"
proof (unfold mem_join_def merge_def, intro allI)
  fix p
  from hd have "a p = Noperm \<or> b p = Noperm"
    unfolding disjoint_def by blast
  then show "cell_join (a p) (b p) (merge_cell (a p) (b p))"
    by (cases "a p"; cases "b p"; auto intro: cell_join.intros)
qed

lemma sub_minus_mem_join:
  assumes "sub m1 m2"
  shows "mem_join m1 (minus m2 m1) m2"
  unfolding mem_join_def sub_def minus_def
proof
  fix p
  from assms have owned: "m1 p \<noteq> Noperm \<Longrightarrow> m2 p = m1 p"
    unfolding sub_def by blast
  show "cell_join (m1 p) (minus_cell (m2 p) (m1 p)) (m2 p)"
    by (cases "m1 p"; cases "m2 p"; auto simp: owned intro: cell_join.intros)
qed

lemma mem_join_sub_l: "mem_join a b c \<Longrightarrow> sub a c"
  unfolding mem_join_def sub_def
  by (auto elim!: cell_join.cases)

lemma mem_join_sub_r: "mem_join a b c \<Longrightarrow> sub b c"
  using mem_join_sub_l mem_join_comm by blast

lemma sub_merge_sub:
  assumes "sub m1 m" "sub m2 m"
  shows "sub (merge m1 m2) m"
  unfolding sub_def merge_def
proof (intro allI impI)
  fix p
  assume owned: "merge_cell (m1 p) (m2 p) \<noteq> Noperm"
  from assms have h1: "m1 p \<noteq> Noperm \<Longrightarrow> m p = m1 p"
    and h2: "m2 p \<noteq> Noperm \<Longrightarrow> m p = m2 p"
    unfolding sub_def by blast+
  have compatible:
    "m1 p \<noteq> Noperm \<Longrightarrow> m2 p \<noteq> Noperm \<Longrightarrow> m1 p = m2 p"
    using h1 h2 by metis
  show "m p = merge_cell (m1 p) (m2 p)"
    using owned compatible
    by (cases "m1 p"; cases "m2 p"; auto simp: h1 h2)
qed

lemma mem_join_disjoint_l_ex:
  assumes "disjoint m1 m3" "mem_join m1 m2 m" "mem_join m3 m4 m"
  shows "\<exists>m5 m6. mem_join m1 m3 m5 \<and> mem_join m5 m6 m"
proof -
  have first: "mem_join m1 m3 (merge m1 m3)"
    by (rule disjoint_merge_mem_join[OF assms(1)])
  have s1: "sub m1 m" by (rule mem_join_sub_l[OF assms(2)])
  have s3: "sub m3 m" by (rule mem_join_sub_l[OF assms(3)])
  have second: "mem_join (merge m1 m3) (minus m (merge m1 m3)) m"
    by (rule sub_minus_mem_join[OF sub_merge_sub[OF s1 s3]])
  show ?thesis using first second by blast
qed

lemma mem_join_disjoint: "mem_join a b c \<Longrightarrow> disjoint a b"
  unfolding mem_join_def disjoint_def
  by (auto elim!: cell_join.cases)

lemma disjoint_mem_join_l:
  assumes "disjoint m1 m4" "mem_join m2 m3 m4"
  shows "disjoint m1 m2"
  unfolding disjoint_def
proof
  fix p
  from assms have outer: "m1 p = Noperm \<or> m4 p = Noperm"
    unfolding disjoint_def by blast
  from outer show "m1 p = Noperm \<or> m2 p = Noperm"
  proof
    assume "m1 p = Noperm"
    then show ?thesis by blast
  next
    assume right: "m4 p = Noperm"
    have "m2 p = Noperm \<and> m3 p = Noperm"
      by (rule mem_join_None3[OF assms(2) right])
    then show ?thesis by blast
  qed
qed

lemma disjoint_mem_join_r:
  "disjoint m1 m4 \<Longrightarrow> mem_join m2 m3 m4 \<Longrightarrow> disjoint m1 m3"
  by (meson disjoint_mem_join_l mem_join_comm)

lemma mem_join_eqmerge:
  assumes "mem_join m1 m2 m3"
  shows "m3 = merge m1 m2"
  by (rule mem_join_eq[OF assms disjoint_merge_mem_join[OF mem_join_disjoint[OF assms]]])

lemma mem_join_merge_assoc_l:
  assumes "disjoint m1 m2" "mem_join (merge m1 m2) m3 m4"
  shows "mem_join m1 (merge m2 m3) m4"
proof -
  from mem_join_assoc2[OF disjoint_merge_mem_join[OF assms(1)] assms(2)]
  obtain m23 where h23: "mem_join m2 m3 m23" and h1: "mem_join m1 m23 m4" by blast
  have "m23 = merge m2 m3" by (rule mem_join_eqmerge[OF h23])
  with h1 show ?thesis by simp
qed

lemma mem_join_merge_assoc_r:
  assumes "disjoint m2 m3" "mem_join m1 (merge m2 m3) m4"
  shows "mem_join (merge m1 m2) m3 m4"
proof -
  from mem_join_assoc1[OF disjoint_merge_mem_join[OF assms(1)] assms(2)]
  obtain m12 where h12: "mem_join m1 m2 m12" and h3: "mem_join m12 m3 m4" by blast
  have "m12 = merge m1 m2" by (rule mem_join_eqmerge[OF h12])
  with h3 show ?thesis by simp
qed

method_setup qcp_solve_empmem = \<open>Scan.succeed (fn ctxt =>
  SIMPLE_METHOD' (QCP_Mem_Automation.solve_empty
    @{thms mem_empty_IS_empty_mem' mem_join_emp_r mem_join_emp_l}
    @{thms mem_join_emp mem_join_emp2 mem_join_emp1 empty_mem_empty} ctxt))\<close>

method solve_empmem = (qcp_solve_empmem)

unbundle no proper_relation_syntax

end
