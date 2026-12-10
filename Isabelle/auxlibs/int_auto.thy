theory int_auto
  imports CompCert_Lib.Integers "HOL-Eisbach.Eisbach"
begin

lemma min_signed_lt0: "Int64.min_signed < 0"
  by (rule Int64.min_signed_neg)

lemma max_signed_gt0: "0 < Int64.max_signed"
  by (simp add: Int64.max_signed_def Int64.half_modulus_def
      Int64.modulus_def)

lemma zdiv_equiv:
  assumes "0 \<le> x" "0 < y"
  shows "zquot x y = x div y"
  using Zbits.Zquot_Zdiv[OF assms(2), of x] assms(1) by simp

lemma zadd_rm_head: "p = q \<Longrightarrow> n+p = n+q" by simp
lemma zadd_rm_tail: "p = q \<Longrightarrow> p+n = q+n" by simp

lemma zdiv_range_le_lt:
  fixes a b c x :: int
  assumes "a \<le> 0" "0 < b" "0 < c" "a \<le> x" "x < b"
  shows "a \<le> x div c \<and> x div c < b"
proof -
  have c_at_least_one: "1 \<le> c" using assms by linarith
  have lower: "a \<le> x div c"
  proof (cases "a = 0")
    case True
    have x_nonnegative: "0 \<le> x" using assms True by linarith
    have quotient_nonnegative_iff: "0 \<le> x div c \<longleftrightarrow> 0 \<le> x"
      by (rule pos_imp_zdiv_nonneg_iff[OF assms(3)])
    show ?thesis using True quotient_nonnegative_iff x_nonnegative by simp
  next
    case False
    have a_negative: "a < 0" using assms False by linarith
    have divisor_step: "a div 1 \<le> a div c"
      by (rule zdiv_mono2_neg[OF a_negative]) (use c_at_least_one in simp_all)
    have dividend_step: "a div c \<le> x div c"
      by (rule zdiv_mono1[OF assms(4) assms(3)])
    show ?thesis using divisor_step dividend_step by simp
  qed
  have upper: "x div c < b"
  proof (cases "0 < x")
    case True
    have "x div c \<le> x" by (rule int_div_le_self[OF True])
    then show ?thesis using assms by linarith
  next
    case False
    have x_nonpositive: "x \<le> 0" using False by simp
    have "x div c \<le> 0 div c"
      by (rule zdiv_mono1[OF x_nonpositive assms(3)])
    then show ?thesis using assms by simp
  qed
  show ?thesis using lower upper by blast
qed

lemma zdiv_range_le_le:
  fixes a b c x :: int
  assumes "a \<le> 0" "0 < b" "0 < c" "a \<le> x" "x \<le> b"
  shows "a \<le> x div c \<and> x div c \<le> b"
proof -
  have c_at_least_one: "1 \<le> c" using assms by linarith
  have lower: "a \<le> x div c"
  proof (cases "a = 0")
    case True
    have x_nonnegative: "0 \<le> x" using assms True by linarith
    have quotient_nonnegative_iff: "0 \<le> x div c \<longleftrightarrow> 0 \<le> x"
      by (rule pos_imp_zdiv_nonneg_iff[OF assms(3)])
    show ?thesis using True quotient_nonnegative_iff x_nonnegative by simp
  next
    case False
    have a_negative: "a < 0" using assms False by linarith
    have divisor_step: "a div 1 \<le> a div c"
      by (rule zdiv_mono2_neg[OF a_negative]) (use c_at_least_one in simp_all)
    have dividend_step: "a div c \<le> x div c"
      by (rule zdiv_mono1[OF assms(4) assms(3)])
    show ?thesis using divisor_step dividend_step by simp
  qed
  have upper: "x div c \<le> b"
  proof (cases "0 < x")
    case True
    have "x div c \<le> x" by (rule int_div_le_self[OF True])
    then show ?thesis using assms by linarith
  next
    case False
    have x_nonpositive: "x \<le> 0" using False by simp
    have "x div c \<le> 0 div c"
      by (rule zdiv_mono1[OF x_nonpositive assms(3)])
    then show ?thesis using assms by simp
  qed
  show ?thesis using lower upper by blast
qed

lemma max_unsigned_gt0: "0 < Int64.max_unsigned"
  by (simp add: Int64.max_unsigned_def Int64.modulus_def)

lemma max_unsigned_val: "Int64.max_unsigned = 18446744073709551615"
  by (simp add: Int64.max_unsigned_def Int64.modulus_def)

lemma max_signed_val: "Int64.max_signed = 9223372036854775807"
  by (simp add: Int64.max_signed_def Int64.half_modulus_def
      Int64.modulus_def)

lemma min_signed_val: "Int64.min_signed = -9223372036854775808"
  by (simp add: Int64.min_signed_def Int64.half_modulus_def
      Int64.modulus_def)

lemma unsigned_mone_val:
  "Make.unsigned (Make.mone::Int64.compcert_int64) = 18446744073709551615"
  using Int64.unsigned_mone
  by (simp add: Int64.max_unsigned_def Int64.modulus_def)

lemma modulus_val: "Int64.modulus = 18446744073709551616"
  by (simp add: Int64.modulus_def)

lemma unsigned_inj:
  assumes "Make.unsigned (a::Int64.compcert_int64) = Make.unsigned b"
  shows "a = b"
proof -
  have "Make.repr (Make.unsigned a) =
      (Make.repr (Make.unsigned b)::Int64.compcert_int64)"
    using assms by simp
  then show ?thesis using Int64.repr_unsigned[of a] Int64.repr_unsigned[of b]
    by simp
qed

lemma minus1lt: "(i::int)-1 < i" by linarith

unbundle bit_operations_syntax

lemma Z_land_range_lo:
  assumes "0 \<le> (x::int)"
  shows "0 \<le> x AND y"
  using assms by simp

lemma Z_land_range_lo_r:
  assumes "0 \<le> (y::int)"
  shows "0 \<le> x AND y"
  using assms by simp

lemma unsigned_zero: "Make.unsigned (Make.zero::Int64.compcert_int64) = 0"
  by (rule Int64.unsigned_zero)

lemma unsigned_one: "Make.unsigned (Make.one::Int64.compcert_int64) = 1"
  by (rule Int64.unsigned_one)

lemma eq_one_zero:
  "Make.eq (Make.one::Int64.compcert_int64) Make.zero = False"
  by (simp add: Int64.eq_def unsigned_one unsigned_zero)

lemma eq_zero_zero:
  "Make.eq (Make.zero::Int64.compcert_int64) Make.zero = True"
  by (simp add: Int64.eq_def unsigned_zero)

lemma negb_true: "(\<not> True) = False" by simp
lemma negb_false: "(\<not> False) = True" by simp

lemma repr_zero:
  "(Make.repr 0::Int64.compcert_int64) = Make.zero"
  by (simp add: Int64.zero_def)

lemma repr_one:
  "(Make.repr 1::Int64.compcert_int64) = Make.one"
  by (simp add: Int64.one_def)

lemma and_zero_zero: "(0::int) AND 0 = 0" by simp
lemma and_one_zero: "(1::int) AND 0 = 0" by simp
lemma and_zero_one: "(0::int) AND 1 = 0" by simp
lemma and_one_one: "(1::int) AND 1 = 1" by simp
lemma or_zero_zero: "(0::int) OR 0 = 0" by simp
lemma or_one_zero: "(1::int) OR 0 = 1" by simp
lemma or_zero_one: "(0::int) OR 1 = 1" by simp
lemma or_one_one: "(1::int) OR 1 = 1" by simp

unbundle no bit_operations_syntax

method unsigned_range =
  (simp add: max_unsigned_val; (linarith | presburger | auto))

text \<open>
  The source @{text int_auto_H} stage normalizes arithmetic occurring in the
  local context before the goal-directed stage runs.  This public method keeps
  that staging explicit; its simp set is deliberately closed.
\<close>

lemmas int_auto_H_simps =
  Int64.add_signed Int64.sub_signed Int64.mul_signed
  unsigned_zero unsigned_one unsigned_mone_val repr_zero repr_one
  eq_one_zero eq_zero_zero negb_true negb_false
  max_unsigned_val max_signed_val min_signed_val
  conj_imp_eq_imp_imp

ML \<open>
structure AUX_Int_Auto =
struct
  val source_heads =
    [@{const_name Make.add}, @{const_name Make.sub}, @{const_name Make.mul},
     @{const_name Make.signed}, @{const_name Make.unsigned},
     @{const_name Make.eq},
     @{const_name zle}, @{const_name zlt}, @{const_name zeq}];

  fun contains_source_form term =
    Term.exists_subterm
      (fn Const (name, _) => member (op =) source_heads name | _ => false) term;

  fun dest_conjunction thm =
    (case try HOLogic.dest_Trueprop (Thm.concl_of thm) of
      SOME (Const (name, _) $ _ $ _) => if name = @{const_name HOL.conj} then SOME thm else NONE
    | _ => NONE);

  fun conjunction_leaves thm =
    (case dest_conjunction thm of
      SOME _ => conjunction_leaves (thm RS @{thm conjunct1}) @
        conjunction_leaves (thm RS @{thm conjunct2})
    | NONE => [thm]);

  fun split_ambient_conjunction thm =
    (case dest_conjunction thm of SOME _ => conjunction_leaves thm | NONE => []);

  fun int_auto_H_tac ctxt st =
    let
      val ambient = Assumption.all_prems_of ctxt;
      val ambient_conjuncts = maps split_ambient_conjunction ambient;
      val has_source_form =
        exists contains_source_form (Thm.prems_of st) orelse
        exists (contains_source_form o Thm.prop_of) ambient;
      val split_conjunctions =
        ALLGOALS (fn i => REPEAT_DETERM (eresolve_tac ctxt [@{thm conjE}] i));
      val rules = Proof_Context.get_thms ctxt "int_auto_H_simps";
      val simps = put_simpset HOL_basic_ss ctxt addsimps rules;
      val normalized_ambient =
        ambient
        |> filter (contains_source_form o Thm.prop_of)
        |> map (Simplifier.full_simplify simps)
        |> filter_out (fn simplified =>
             exists (fn original => Thm.prop_of simplified aconv Thm.prop_of original) ambient);
      val active_facts = ambient_conjuncts @ normalized_ambient;
      val insert_active =
        if null active_facts then all_tac
        else ALLGOALS (Method.insert_tac ctxt active_facts);
      val normalize_source =
        if has_source_form then ALLGOALS (full_simp_tac simps) else all_tac;
    in (split_conjunctions THEN insert_active THEN normalize_source) st end;
end
\<close>

method_setup int_auto_H =
  \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (AUX_Int_Auto.int_auto_H_tac ctxt))\<close>

method int_auto_base =
  (simp only: int_max_unsigned_def int_max_signed_def int_min_signed_def
      max_unsigned_val max_signed_val min_signed_val;
    (presburger | linarith))

method int_auto =
  (int_auto_H;
   ((rule Int64.signed_repr; (assumption | int_auto_base)) |
   (rule Int64.unsigned_repr; (assumption | int_auto_base)) |
   (simp only: unsigned_zero unsigned_one repr_zero repr_one eq_one_zero
      eq_zero_zero negb_true negb_false and_zero_zero and_one_zero
      and_zero_one and_one_one or_zero_zero or_one_zero or_zero_one or_one_one;
    int_auto_base) |
   int_auto_base))

method int_auto_notation = (int_auto)

end
