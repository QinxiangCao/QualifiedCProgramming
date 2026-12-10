theory Integers
  imports "./Coqlib" "./Zbits" Word_Lib.More_Word
begin

datatype (plugins del: "quickcheck") comparison = Ceq | Cne | Clt | Cle | Cgt | Cge

type_synonym 'w compcert_int = "'w word"

fun negate_comparison :: "comparison \<Rightarrow> comparison" where
  "negate_comparison Ceq = Cne"
| "negate_comparison Cne = Ceq"
| "negate_comparison Clt = Cge"
| "negate_comparison Cle = Cgt"
| "negate_comparison Cgt = Cle"
| "negate_comparison Cge = Clt"

fun swap_comparison :: "comparison \<Rightarrow> comparison" where
  "swap_comparison Ceq = Ceq"
| "swap_comparison Cne = Cne"
| "swap_comparison Clt = Cgt"
| "swap_comparison Cle = Cge"
| "swap_comparison Cgt = Clt"
| "swap_comparison Cge = Cle"

locale WORDSIZE =
  fixes wordsize :: nat
  assumes wordsize_not_zero: "wordsize \<noteq> 0"

locale Make = WORDSIZE wordsize
  for wordsize :: nat +
  fixes width_type :: "'w::len itself"
  assumes width_matches: "LENGTH('w) = wordsize"
begin

definition zwordsize :: int where "zwordsize = int wordsize"
definition modulus :: int where "modulus = 2 ^ wordsize"
definition half_modulus :: int where "half_modulus = modulus div 2"
definition max_unsigned :: int where "max_unsigned = modulus - 1"
definition max_signed :: int where "max_signed = half_modulus - 1"
definition min_signed :: int where "min_signed = - half_modulus"
definition cast_unsigned :: "int \<Rightarrow> int" where
  "cast_unsigned z = z mod modulus"
definition cast_signed :: "int \<Rightarrow> int" where
  "cast_signed z = (let u = cast_unsigned z in
    if u < half_modulus then u else u - modulus)"

lemma wordsize_pos: "0 < zwordsize"
  using wordsize_not_zero by (simp add: zwordsize_def)

lemma modulus_power: "modulus = two_p zwordsize"
  by (simp add: modulus_def zwordsize_def two_p_def)

lemma modulus_gt_one: "1 < modulus"
  using wordsize_pos modulus_power
  by (simp add: zwordsize_def two_p_def)

lemma modulus_pos: "0 < modulus"
  using modulus_gt_one by linarith

end

text \<open>The polymorphic record-carrier alias is a static member of Make.
  Declaring it in the parameterized locale would capture its fixed type
  arguments and shadow the mathematical integer type in local signatures.\<close>
context begin
local_setup \<open>Local_Theory.map_background_naming
  (Name_Space.mandatory_path "Make")\<close>
type_synonym 'w int = "'w::len word"
end

context Make
begin

definition mkint :: "int \<Rightarrow> 'w Make.int" where
  "mkint z = word_of_int z"

definition intval :: "'w Make.int \<Rightarrow> int" where
  "intval w = uint w"

lemma intrange: "-1 < intval x \<and> intval x < modulus"
proof -
  have lower: "-1 < intval x"
    using uint_nonnegative[of x] unfolding intval_def by linarith
  have upper: "intval x < modulus"
    using uint_range'[of x] width_matches by (simp add: intval_def modulus_def)
  show ?thesis using lower upper by simp
qed

lemma mkint_valid:
  assumes "-1 < z" "z < modulus"
  shows "intval (mkint z) = z"
proof -
  have nonnegative: "0 \<le> z" using assms by linarith
  have reduced: "z mod modulus = z"
    by (rule mod_pos_pos_trivial[OF nonnegative assms(2)])
  show ?thesis
    using reduced width_matches
    by (simp add: intval_def mkint_def modulus_def uint_word_of_int)
qed

definition Z_mod_modulus :: "int \<Rightarrow> int" where
  "Z_mod_modulus z = z mod modulus"

lemma Z_mod_modulus_range:
  "0 \<le> Z_mod_modulus z \<and> Z_mod_modulus z < modulus"
  by (simp add: Z_mod_modulus_def modulus_def)

lemma Z_mod_modulus_range':
  "-1 < Z_mod_modulus z \<and> Z_mod_modulus z < modulus"
  using Z_mod_modulus_range[of z] by linarith

lemma Z_mod_modulus_eq: "Z_mod_modulus z = z mod modulus"
  by (simp add: Z_mod_modulus_def)

definition unsigned :: "'w Make.int \<Rightarrow> int" where
  "unsigned w = intval w"

definition signed :: "'w Make.int \<Rightarrow> int" where
  "signed w = (if unsigned w < half_modulus
    then unsigned w else unsigned w - modulus)"

definition repr :: "int \<Rightarrow> 'w Make.int" where
  "repr z = mkint (z mod (2 ^ LENGTH('w)))"

lemma repr_source_equation:
  "repr z = mkint (Z_mod_modulus z)"
  using width_matches
  by (simp add: repr_def Z_mod_modulus_def modulus_def)

definition zero :: "'w Make.int" where "zero = repr 0"
definition one :: "'w Make.int" where "one = repr 1"
definition mone :: "'w Make.int" where "mone = repr (-1)"
definition iwordsize :: "'w Make.int" where "iwordsize = repr zwordsize"

lemma mkint_eq:
  "x = y \<Longrightarrow> mkint x = (mkint y :: 'w Make.int)"
  by simp

lemma intval_inj:
  "intval x = intval y \<Longrightarrow> x = y"
  by (simp add: intval_def word_uint_eq_iff)

definition eq_dec :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> bool" where
  "eq_dec x y \<longleftrightarrow> x = y"

lemma eq_dec_correct: "eq_dec x y \<longleftrightarrow> x = y"
  by (rule eq_dec_def)

definition eq :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> bool" where
  "eq x y \<longleftrightarrow> unsigned x = unsigned y"
definition lt :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> bool" where
  "lt x y \<longleftrightarrow> signed x < signed y"
definition ltu :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> bool" where
  "ltu x y \<longleftrightarrow> unsigned x < unsigned y"

definition neg :: "'w Make.int \<Rightarrow> 'w Make.int" where
  "neg x = repr (- unsigned x)"
definition add :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "add x y = repr (unsigned x + unsigned y)"
definition sub :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "sub x y = repr (unsigned x - unsigned y)"
definition mul :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "mul x y = repr (unsigned x * unsigned y)"

definition divs :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "divs x y = repr (zquot (signed x) (signed y))"
definition mods :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "mods x y = repr (zrem (signed x) (signed y))"
definition divu :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "divu x y = repr (unsigned x div unsigned y)"
definition modu :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "modu x y = repr (unsigned x mod unsigned y)"

unbundle bit_operations_syntax

definition "and" :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "and x y = repr (unsigned x AND unsigned y)"
definition "or" :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "or x y = repr (unsigned x OR unsigned y)"
definition xor :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "xor x y = repr (unsigned x XOR unsigned y)"
definition "not" :: "'w Make.int \<Rightarrow> 'w Make.int" where
  "not x = xor x mone"

definition shl :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "shl x y = repr (push_bit (nat (unsigned y)) (unsigned x))"
definition shru :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "shru x y = repr (drop_bit (nat (unsigned y)) (unsigned x))"
definition shr :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "shr x y = repr (drop_bit (nat (unsigned y)) (signed x))"

definition rol :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "rol x y = (let n = unsigned y mod zwordsize in
    repr (push_bit (nat n) (unsigned x) OR
      drop_bit (nat (zwordsize-n)) (unsigned x)))"
definition ror :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "ror x y = (let n = unsigned y mod zwordsize in
    repr (drop_bit (nat n) (unsigned x) OR
      push_bit (nat (zwordsize-n)) (unsigned x)))"
definition rolm ::
    "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "rolm x amount m = and (rol x amount) m"
definition shrx :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "shrx x y = divs x (shl one y)"

definition mulhu :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "mulhu x y = repr ((unsigned x * unsigned y) div modulus)"
definition mulhs :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "mulhs x y = repr ((signed x * signed y) div modulus)"

unbundle no bit_operations_syntax

definition negative :: "'w Make.int \<Rightarrow> 'w Make.int" where
  "negative x = (if lt x zero then one else zero)"
definition add_carry ::
    "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "add_carry x y carry =
    (if unsigned x + unsigned y + unsigned carry < modulus then zero else one)"
definition add_overflow ::
    "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "add_overflow x y carry = (let s = signed x + signed y + signed carry in
    if min_signed \<le> s \<and> s \<le> max_signed then zero else one)"
definition sub_borrow ::
    "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "sub_borrow x y borrow =
    (if unsigned x - unsigned y - unsigned borrow < 0 then one else zero)"
definition sub_overflow ::
    "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "sub_overflow x y borrow = (let s = signed x - signed y - signed borrow in
    if min_signed \<le> s \<and> s \<le> max_signed then zero else one)"
definition shr_carry :: "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "shr_carry x y =
    (if lt x zero \<and> \<not> eq (and x (sub (shl one y) one)) zero
     then one else zero)"

definition zero_ext :: "int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "zero_ext n x = repr (Zzero_ext n (unsigned x))"
definition sign_ext :: "int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int" where
  "sign_ext n x = repr (Zsign_ext n (unsigned x))"

definition one_bits :: "'w Make.int \<Rightarrow> 'w Make.int list" where
  "one_bits x = map repr (Z_one_bits wordsize (unsigned x) 0)"
definition is_power2 :: "'w Make.int \<Rightarrow> 'w Make.int option" where
  "is_power2 x = map_option repr (Z_is_power2 (unsigned x))"

fun cmp :: "comparison \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> bool" where
  "cmp Ceq x y = eq x y"
| "cmp Cne x y = (\<not> eq x y)"
| "cmp Clt x y = lt x y"
| "cmp Cle x y = (\<not> lt y x)"
| "cmp Cgt x y = lt y x"
| "cmp Cge x y = (\<not> lt x y)"

fun cmpu :: "comparison \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> bool" where
  "cmpu Ceq x y = eq x y"
| "cmpu Cne x y = (\<not> eq x y)"
| "cmpu Clt x y = ltu x y"
| "cmpu Cle x y = (\<not> ltu y x)"
| "cmpu Cgt x y = ltu y x"
| "cmpu Cge x y = (\<not> ltu x y)"

definition is_false :: "'w Make.int \<Rightarrow> bool" where
  "is_false x \<longleftrightarrow> x = zero"
definition is_true :: "'w Make.int \<Rightarrow> bool" where
  "is_true x \<longleftrightarrow> x \<noteq> zero"
definition notbool :: "'w Make.int \<Rightarrow> 'w Make.int" where
  "notbool x = (if eq x zero then one else zero)"

definition divmodu2 ::
    "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow>
      ('w Make.int \<times> 'w Make.int) option" where
  "divmodu2 high low divisor =
    (if divisor = zero then None else
      (let dividend = unsigned high * modulus + unsigned low;
           q = dividend div unsigned divisor;
           r = dividend mod unsigned divisor
       in if q \<le> max_unsigned then Some (repr q, repr r) else None))"

definition divmods2 ::
    "'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow> 'w Make.int \<Rightarrow>
      ('w Make.int \<times> 'w Make.int) option" where
  "divmods2 high low divisor =
    (if divisor = zero then None else
      (let dividend = signed high * modulus + unsigned low;
           q = zquot dividend (signed divisor);
           r = zrem dividend (signed divisor)
       in if min_signed \<le> q \<and> q \<le> max_signed
          then Some (repr q, repr r) else None))"

lemma wordsize_nat_pos: "0 < wordsize"
  using wordsize_not_zero by simp

lemma half_modulus_power: "half_modulus = two_p (zwordsize - 1)"
proof -
  obtain n where wordsize_suc: "wordsize = Suc n"
    using wordsize_nat_pos by (cases wordsize) auto
  show ?thesis
    unfolding half_modulus_def modulus_def zwordsize_def two_p_def
    using wordsize_suc by simp
qed

lemma half_modulus_modulus: "modulus = 2 * half_modulus"
proof -
  obtain n where wordsize_suc: "wordsize = Suc n"
    using wordsize_nat_pos by (cases wordsize) auto
  show ?thesis
    unfolding half_modulus_def modulus_def
    using wordsize_suc by (simp add: power_Suc)
qed

lemma half_modulus_pos: "0 < half_modulus"
  using modulus_pos half_modulus_modulus by linarith

lemma min_signed_neg: "min_signed < 0"
  by (simp add: min_signed_def half_modulus_pos)

lemma max_signed_pos: "0 \<le> max_signed"
  using half_modulus_pos by (simp add: max_signed_def)

lemma wordsize_max_unsigned: "zwordsize \<le> max_unsigned"
proof -
  have nonnegative: "0 \<le> zwordsize" by (simp add: zwordsize_def)
  have strict: "zwordsize < two_p zwordsize"
    by (rule two_p_strict[OF nonnegative])
  have power: "two_p zwordsize = modulus"
    by (simp add: zwordsize_def modulus_def two_p_def)
  show ?thesis using strict power by (simp add: max_unsigned_def)
qed

lemma two_wordsize_max_unsigned:
  "2 * zwordsize - 1 \<le> max_unsigned"
proof -
  have nonnegative: "0 \<le> zwordsize" by (simp add: zwordsize_def)
  have strict: "2 * zwordsize - 1 < two_p zwordsize"
    by (rule two_p_strict_2[OF nonnegative])
  have power: "two_p zwordsize = modulus"
    by (simp add: zwordsize_def modulus_def two_p_def)
  show ?thesis using strict power by (simp add: max_unsigned_def)
qed

lemma max_signed_unsigned: "max_signed < max_unsigned"
  using half_modulus_pos half_modulus_modulus
  by (simp add: max_signed_def max_unsigned_def; linarith)

lemma unsigned_repr_eq:
  "unsigned (repr z) = z mod modulus"
  by (simp add: unsigned_def intval_def repr_def mkint_def Z_mod_modulus_def
      modulus_def uint_word_of_int width_matches mod_mod_trivial)

lemma signed_repr_eq:
  "signed (repr z) =
    (if z mod modulus < half_modulus
     then z mod modulus else z mod modulus - modulus)"
  by (simp add: signed_def unsigned_repr_eq)

definition eqm :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "eqm x y \<longleftrightarrow> Zbits.eqmod modulus x y"

lemma eqm_refl: "eqm x x"
  by (simp add: eqm_def Zbits.eqmod_refl)

lemma eqm_refl2: "x = y \<Longrightarrow> eqm x y"
  by (simp add: eqm_def Zbits.eqmod_refl2)

lemma eqm_sym: "eqm x y \<Longrightarrow> eqm y x"
  by (simp add: eqm_def Zbits.eqmod_sym)

lemma eqm_trans: "eqm x y \<Longrightarrow> eqm y z \<Longrightarrow> eqm x z"
  by (meson Zbits.eqmod_trans eqm_def)

lemma eqm_small_eq:
  assumes "eqm x y" "0 \<le> x" "x < modulus" "0 \<le> y" "y < modulus"
  shows "x = y"
  using Zbits.eqmod_small_eq[OF modulus_pos, of x y] assms
  by (simp add: eqm_def)

lemma eqm_add:
  "eqm a b \<Longrightarrow> eqm c d \<Longrightarrow> eqm (a+c) (b+d)"
  by (simp add: eqm_def Zbits.eqmod_add)

lemma eqm_neg: "eqm x y \<Longrightarrow> eqm (-x) (-y)"
  by (simp add: eqm_def Zbits.eqmod_neg)

lemma eqm_sub:
  "eqm a b \<Longrightarrow> eqm c d \<Longrightarrow> eqm (a-c) (b-d)"
  by (simp add: eqm_def Zbits.eqmod_sub)

lemma eqm_mult:
  "eqm a c \<Longrightarrow> eqm b d \<Longrightarrow> eqm (a*b) (c*d)"
  by (simp add: eqm_def Zbits.eqmod_mult)

lemma eqm_mod_eq:
  "eqm x y \<Longrightarrow> x mod modulus = y mod modulus"
  by (simp add: eqm_def Zbits.eqmod_mod_eq modulus_pos)

lemma eqm_same_bits:
  assumes "\<And>i. 0 \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
    Ztestbit x i = Ztestbit y i"
  shows "eqm x y"
proof -
  have source_range:
      "\<And>i. 0 \<le> i \<Longrightarrow> i < int wordsize \<Longrightarrow>
        Ztestbit x i = Ztestbit y i"
    using assms by (simp add: zwordsize_def)
  have related: "Zbits.eqmod (two_power_nat wordsize) x y"
    by (rule Zbits.eqmod_same_bits[OF source_range])
  show ?thesis using related
    by (simp add: eqm_def modulus_def two_power_nat_def)
qed

lemma same_bits_eqm:
  assumes "eqm x y" "0 \<le> i" "i < zwordsize"
  shows "Ztestbit x i = Ztestbit y i"
proof -
  have related: "Zbits.eqmod (two_power_nat wordsize) x y"
    using assms(1)
    by (simp add: eqm_def modulus_def two_power_nat_def)
  have range: "0 \<le> i" "i < int wordsize"
    using assms by (simp_all add: zwordsize_def)
  show ?thesis by (rule Zbits.same_bits_eqmod[OF related range])
qed

lemma eqm_samerepr: "eqm x y \<Longrightarrow> repr x = repr y"
proof -
  assume related: "eqm x y"
  have mod_equal: "x mod modulus = y mod modulus"
    by (rule eqm_mod_eq[OF related])
  have "unsigned (repr x) = unsigned (repr y)"
    using mod_equal by (simp add: unsigned_repr_eq)
  then show ?thesis unfolding unsigned_def by (rule intval_inj)
qed

lemma eqm_unsigned_repr: "eqm z (unsigned (repr z))"
  unfolding unsigned_repr_eq eqm_def
  by (rule Zbits.eqmod_mod[OF modulus_pos])

lemma eqm_unsigned_repr_l:
  "eqm a b \<Longrightarrow> eqm (unsigned (repr a)) b"
  by (meson eqm_sym eqm_trans eqm_unsigned_repr)

lemma eqm_unsigned_repr_r:
  "eqm a b \<Longrightarrow> eqm a (unsigned (repr b))"
  by (meson eqm_trans eqm_unsigned_repr)

lemma eqm_signed_unsigned: "eqm (signed x) (unsigned x)"
proof (cases "unsigned x < half_modulus")
  case True
  then show ?thesis by (simp add: signed_def eqm_refl)
next
  case False
  have "signed x = unsigned x + (-1) * modulus"
    using False by (simp add: signed_def algebra_simps)
  then show ?thesis unfolding eqm_def Zbits.eqmod_def by blast
qed

lemma eqm_signed_repr: "eqm z (signed (repr z))"
  by (meson eqm_sym eqm_signed_unsigned eqm_trans eqm_unsigned_repr)

lemma unsigned_range:
  "0 \<le> unsigned i \<and> unsigned i < modulus"
  using uint_range'[of i] width_matches
  by (simp add: unsigned_def intval_def modulus_def)

lemma unsigned_range_2:
  "0 \<le> unsigned i \<and> unsigned i \<le> max_unsigned"
  using unsigned_range[of i] by (simp add: max_unsigned_def)

lemma signed_range:
  "min_signed \<le> signed i \<and> signed i \<le> max_signed"
proof (cases "unsigned i < half_modulus")
  case True
  then show ?thesis using unsigned_range[of i] half_modulus_pos
    by (simp add: signed_def min_signed_def max_signed_def)
next
  case False
  then show ?thesis using unsigned_range[of i] half_modulus_modulus
    by (simp add: signed_def min_signed_def max_signed_def; linarith)
qed

lemma repr_unsigned: "repr (unsigned i) = i"
proof -
  have range: "0 \<le> intval i \<and> intval i < modulus"
    using intrange[of i] by linarith
  have reduced: "intval i mod modulus = intval i"
    using range modulus_pos by simp
  show ?thesis
    unfolding repr_def unsigned_def mkint_def Z_mod_modulus_def
    using reduced by (simp add: intval_def)
qed

lemma repr_signed: "repr (signed i) = i"
proof -
  have "repr (signed i) = repr (unsigned i)"
    by (rule eqm_samerepr[OF eqm_signed_unsigned])
  then show ?thesis by (simp add: repr_unsigned)
qed

lemma eqm_repr_eq: "eqm x (unsigned y) \<Longrightarrow> repr x = y"
  by (metis eqm_samerepr repr_unsigned)

lemma unsigned_repr:
  assumes "0 \<le> z" "z \<le> max_unsigned"
  shows "unsigned (repr z) = z"
proof -
  have "z < modulus" using assms by (simp add: max_unsigned_def)
  then show ?thesis using assms
    by (simp add: unsigned_repr_eq mod_pos_pos_trivial)
qed

lemma word_representation_bijection:
  "bij_betw unsigned UNIV {z. 0 \<le> z \<and> z < modulus}"
proof (rule bij_betw_imageI)
  show "inj_on unsigned UNIV"
    unfolding inj_on_def by (metis repr_unsigned)
  show "unsigned ` UNIV = {z. 0 \<le> z \<and> z < modulus}"
  proof
    show "unsigned ` UNIV \<subseteq> {z. 0 \<le> z \<and> z < modulus}"
      using unsigned_range by auto
    show "{z. 0 \<le> z \<and> z < modulus} \<subseteq> unsigned ` UNIV"
    proof
      fix z
      assume range: "z \<in> {z. 0 \<le> z \<and> z < modulus}"
      have upper: "z \<le> max_unsigned"
        using range by (simp add: max_unsigned_def)
      have exact: "unsigned (repr z) = z"
        by (rule unsigned_repr) (use range upper in auto)
      show "z \<in> unsigned ` UNIV"
        by (rule image_eqI[where x="repr z"]) (use exact in auto)
    qed
  qed
qed

lemma signed_repr:
  assumes "min_signed \<le> z" "z \<le> max_signed"
  shows "signed (repr z) = z"
proof (cases "0 \<le> z")
  case True
  have z_below_half: "z < half_modulus"
    using assms by (simp add: max_signed_def)
  have z_below_modulus: "z < modulus"
    using z_below_half half_modulus_modulus half_modulus_pos by linarith
  have z_mod: "z mod modulus = z"
    by (rule mod_pos_pos_trivial[OF True z_below_modulus])
  show ?thesis
    by (simp add: signed_repr_eq z_mod z_below_half)
next
  case False
  have z_negative: "z < 0" using False by simp
  have min_value: "min_signed = - half_modulus"
    by (simp add: min_signed_def)
  have shifted_nonnegative: "0 \<le> z + modulus"
    using assms min_value half_modulus_modulus half_modulus_pos by linarith
  have shifted_below: "z + modulus < modulus" using z_negative by simp
  have shifted_mod: "(z + modulus) mod modulus = z + modulus"
    by (rule mod_pos_pos_trivial[OF shifted_nonnegative shifted_below])
  have z_mod: "z mod modulus = z + modulus"
    using shifted_mod by simp
  have not_below_half: "\<not> z + modulus < half_modulus"
    using assms min_value half_modulus_modulus by linarith
  show ?thesis
    by (simp add: signed_repr_eq z_mod not_below_half)
qed

lemma signed_eq_unsigned:
  assumes "unsigned x \<le> max_signed"
  shows "signed x = unsigned x"
  using assms by (simp add: signed_def max_signed_def)

lemma signed_positive:
  "0 \<le> signed x \<longleftrightarrow> unsigned x \<le> max_signed"
proof (cases "unsigned x < half_modulus")
  case True
  have signed_eq: "signed x = unsigned x"
    using True by (simp add: signed_def)
  have lhs: "0 \<le> signed x" using signed_eq unsigned_range[of x] by simp
  have rhs: "unsigned x \<le> max_signed"
    using True by (simp add: max_signed_def)
  show ?thesis using lhs rhs by simp
next
  case False
  have signed_eq: "signed x = unsigned x - modulus"
    using False by (simp add: signed_def)
  have lhs: "\<not> 0 \<le> signed x"
    using signed_eq unsigned_range[of x] half_modulus_modulus by linarith
  have rhs: "\<not> unsigned x \<le> max_signed"
    using False by (simp add: max_signed_def)
  show ?thesis using lhs rhs by simp
qed

lemma unsigned_zero: "unsigned zero = 0"
  by (simp add: zero_def unsigned_repr_eq)

lemma unsigned_one: "unsigned one = 1"
proof -
  have "1 < modulus" using half_modulus_pos half_modulus_modulus by linarith
  then show ?thesis by (simp add: one_def unsigned_repr_eq mod_pos_pos_trivial)
qed

lemma unsigned_mone: "unsigned mone = modulus - 1"
proof -
  have minus_one_mod: "(-1::int) mod modulus = modulus - 1"
    by (rule int_mod_pos_eq[of "-1" modulus "-1" "modulus-1"])
      (use modulus_pos in linarith)+
  show ?thesis by (simp add: mone_def unsigned_repr_eq minus_one_mod)
qed

lemma signed_zero: "signed zero = 0"
  using half_modulus_pos by (simp add: signed_def unsigned_zero)

lemma signed_one:
  assumes "1 < zwordsize"
  shows "signed one = 1"
proof -
  have wordsize_gt_one: "1 < wordsize" using assms by (simp add: zwordsize_def)
  obtain n where wordsize_shape: "wordsize = Suc (Suc n)"
    using wordsize_gt_one by (cases wordsize; cases "wordsize - 1") auto
  have half_shape: "half_modulus = (2::int) ^ Suc n"
    unfolding half_modulus_def modulus_def
    using wordsize_shape by (simp add: power_Suc)
  have power_positive: "0 < (2::int)^n" by simp
  have "1 < half_modulus" using half_shape power_positive
    by (simp add: power_Suc; linarith)
  then show ?thesis by (simp add: signed_def unsigned_one)
qed

lemma signed_mone: "signed mone = -1"
  using half_modulus_modulus half_modulus_pos
  by (simp add: signed_def unsigned_mone; linarith)

lemma one_not_zero: "one \<noteq> zero"
proof
  assume "one = zero"
  then have "unsigned one = unsigned zero" by simp
  then show False using unsigned_one unsigned_zero by simp
qed

lemma unsigned_repr_wordsize: "unsigned iwordsize = zwordsize"
proof -
  have "0 \<le> zwordsize" by (simp add: zwordsize_def)
  moreover have "zwordsize < modulus"
    using wordsize_pos by (simp add: zwordsize_def modulus_def)
  ultimately show ?thesis
    by (simp add: iwordsize_def unsigned_repr_eq mod_pos_pos_trivial)
qed

lemma eq_sym: "eq x y = eq y x"
  by (simp add: eq_def eq_commute)

lemma eq_spec: "(if eq x y then x = y else x \<noteq> y)"
  by (simp add: eq_def word_uint_eq_iff unsigned_def intval_def)

lemma eq_true: "eq x x"
  by (simp add: eq_def)

lemma eq_false: "x \<noteq> y \<Longrightarrow> \<not> eq x y"
  by (simp add: eq_def word_uint_eq_iff unsigned_def intval_def)

lemma same_if_eq: "eq x y \<Longrightarrow> x = y"
  by (simp add: eq_def word_uint_eq_iff unsigned_def intval_def)

lemma eq_signed: "eq x y \<longleftrightarrow> signed x = signed y"
proof
  assume "eq x y"
  then show "signed x = signed y" by (simp add: eq_def signed_def)
next
  assume signed_equal: "signed x = signed y"
  have "repr (signed x) = repr (signed y)" using signed_equal by simp
  then show "eq x y"
    by (simp add: repr_signed eq_def word_uint_eq_iff unsigned_def intval_def)
qed

lemma add_unsigned: "add x y = repr (unsigned x + unsigned y)"
  by (simp add: add_def)

lemma add_signed: "add x y = repr (signed x + signed y)"
proof -
  have "eqm (unsigned x + unsigned y) (signed x + signed y)"
    by (rule eqm_add; rule eqm_sym; rule eqm_signed_unsigned)
  then show ?thesis by (simp add: add_def eqm_samerepr)
qed

lemma add_commut: "add x y = add y x"
  by (simp add: add_def add.commute)

lemma add_zero: "add x zero = x"
  by (simp add: add_def unsigned_zero repr_unsigned)

lemma add_zero_l: "add zero x = x"
proof -
  have "add zero x = add x zero" by (rule add_commut)
  also have "... = x" by (rule add_zero)
  finally show ?thesis .
qed

lemma add_assoc: "add (add x y) z = add x (add y z)"
proof (rule intval_inj)
  show "intval (add (add x y) z) = intval (add x (add y z))"
    by (simp add: add_def unsigned_def[symmetric] unsigned_repr_eq mod_simps ac_simps)
qed

lemma add_permut: "add x (add y z) = add y (add x z)"
proof -
  have "add x (add y z) = add (add x y) z"
    by (rule sym, rule add_assoc)
  also have "... = add (add y x) z"
    using add_commut[of x y] by simp
  also have "... = add y (add x z)" by (rule add_assoc)
  finally show ?thesis .
qed

lemma add_neg_zero: "add x (neg x) = zero"
proof -
  have normalized_neg: "eqm (unsigned (repr (- unsigned x))) (- unsigned x)"
    by (rule eqm_sym, rule eqm_unsigned_repr)
  have normalized_sum:
      "eqm (unsigned x + unsigned (repr (- unsigned x)))
        (unsigned x + (- unsigned x))"
    by (rule eqm_add[OF eqm_refl normalized_neg])
  have zero_sum: "eqm (unsigned x + (- unsigned x)) 0"
    by (rule eqm_refl2) simp
  have "eqm (unsigned x + unsigned (repr (- unsigned x))) 0"
    by (rule eqm_trans[OF normalized_sum zero_sum])
  then show ?thesis by (simp add: add_def neg_def zero_def eqm_samerepr)
qed

lemma unsigned_add_carry:
  "unsigned (add x y) =
    unsigned x + unsigned y - unsigned (add_carry x y zero) * modulus"
proof -
  let ?s = "unsigned x + unsigned y"
  have x_range: "0 \<le> unsigned x" "unsigned x < modulus"
    using unsigned_range[of x] by auto
  have y_range: "0 \<le> unsigned y" "unsigned y < modulus"
    using unsigned_range[of y] by auto
  show ?thesis
  proof (cases "?s < modulus")
    case True
    have sum_mod: "?s mod modulus = ?s"
      by (rule mod_pos_pos_trivial) (use x_range y_range True in linarith)+
    show ?thesis
      using True sum_mod
      by (simp add: add_def add_carry_def unsigned_repr_eq unsigned_zero)
  next
    case False
    have sum_mod: "?s mod modulus = ?s - modulus"
      by (rule int_mod_pos_eq[of ?s modulus 1 "?s-modulus"])
        (use x_range y_range False modulus_pos in linarith)+
    show ?thesis
      using False sum_mod
      by (simp add: add_def add_carry_def unsigned_repr_eq unsigned_zero unsigned_one)
  qed
qed

lemma unsigned_add_either:
  "unsigned (add x y) = unsigned x + unsigned y \<or>
   unsigned (add x y) = unsigned x + unsigned y - modulus"
proof -
  let ?s = "unsigned x + unsigned y"
  have x_range: "0 \<le> unsigned x" "unsigned x < modulus"
    using unsigned_range[of x] by auto
  have y_range: "0 \<le> unsigned y" "unsigned y < modulus"
    using unsigned_range[of y] by auto
  show ?thesis
  proof (cases "?s < modulus")
    case True
    have sum_mod: "?s mod modulus = ?s"
      by (rule mod_pos_pos_trivial) (use x_range y_range True in linarith)+
    then show ?thesis by (simp add: add_def unsigned_repr_eq)
  next
    case False
    have sum_mod: "?s mod modulus = ?s - modulus"
      by (rule int_mod_pos_eq[of ?s modulus 1 "?s-modulus"])
        (use x_range y_range False modulus_pos in linarith)+
    then show ?thesis by (simp add: add_def unsigned_repr_eq)
  qed
qed

lemma neg_repr: "neg (repr z) = repr (-z)"
proof -
  have "eqm (- unsigned (repr z)) (-z)"
    by (rule eqm_neg, rule eqm_sym, rule eqm_unsigned_repr)
  then show ?thesis by (simp add: neg_def eqm_samerepr)
qed

lemma neg_zero: "neg zero = zero"
proof -
  have "neg zero = repr (- unsigned zero)" by (simp add: neg_def)
  also have "... = repr 0" using unsigned_zero by simp
  also have "... = zero" by (simp add: zero_def)
  finally show ?thesis .
qed

lemma neg_involutive: "neg (neg x) = x"
proof -
  have normalized:
      "eqm (unsigned (repr (- unsigned x))) (- unsigned x)"
    by (rule eqm_sym, rule eqm_unsigned_repr)
  have negated:
      "eqm (- unsigned (repr (- unsigned x))) (- (- unsigned x))"
    by (rule eqm_neg[OF normalized])
  have simplified: "eqm (- (- unsigned x)) (unsigned x)"
    by (rule eqm_refl2) simp
  have "eqm (- unsigned (repr (- unsigned x))) (unsigned x)"
    by (rule eqm_trans[OF negated simplified])
  then show ?thesis by (simp add: neg_def eqm_repr_eq)
qed

lemma neg_add_distr: "neg (add x y) = add (neg x) (neg y)"
proof -
  have normalized_sum:
      "eqm (- unsigned (repr (unsigned x + unsigned y)))
        (- (unsigned x + unsigned y))"
    by (rule eqm_neg, rule eqm_sym, rule eqm_unsigned_repr)
  have distribute:
      "eqm (- (unsigned x + unsigned y))
        ((- unsigned x) + (- unsigned y))"
    by (rule eqm_refl2) (simp add: algebra_simps)
  have normalized_parts:
      "eqm ((- unsigned x) + (- unsigned y))
        (unsigned (repr (- unsigned x)) + unsigned (repr (- unsigned y)))"
    by (rule eqm_add; rule eqm_unsigned_repr)
  have combined:
      "eqm (- unsigned (repr (unsigned x + unsigned y)))
        (unsigned (repr (- unsigned x)) + unsigned (repr (- unsigned y)))"
    by (rule eqm_trans[OF normalized_sum],
        rule eqm_trans[OF distribute normalized_parts])
  show ?thesis
    unfolding neg_def add_def by (rule eqm_samerepr[OF combined])
qed

lemma sub_zero_l: "sub x zero = x"
  by (simp add: sub_def unsigned_zero repr_unsigned)

lemma sub_zero_r: "sub zero x = neg x"
  by (simp add: sub_def neg_def unsigned_zero)

lemma sub_add_opp: "sub x y = add x (neg y)"
proof -
  have difference: "eqm (unsigned x - unsigned y) (unsigned x + (- unsigned y))"
    by (rule eqm_refl2) (simp add: algebra_simps)
  have normalized_neg:
      "eqm (unsigned x + (- unsigned y))
        (unsigned x + unsigned (repr (- unsigned y)))"
    by (rule eqm_add[OF eqm_refl eqm_unsigned_repr])
  have related:
      "eqm (unsigned x - unsigned y)
        (unsigned x + unsigned (repr (- unsigned y)))"
    by (rule eqm_trans[OF difference normalized_neg])
  show ?thesis unfolding sub_def add_def neg_def
    by (rule eqm_samerepr[OF related])
qed

lemma sub_idem: "sub x x = zero"
  by (simp add: sub_def zero_def)

lemma sub_add_l: "sub (add x y) z = add (sub x z) y"
proof -
  have "sub (add x y) z = add (add x y) (neg z)" by (rule sub_add_opp)
  also have "... = add x (add y (neg z))" by (rule add_assoc)
  also have "... = add x (add (neg z) y)"
    using add_commut[of y "neg z"] by simp
  also have "... = add (add x (neg z)) y" by (rule sym, rule add_assoc)
  also have "... = add (sub x z) y" using sub_add_opp[of x z] by simp
  finally show ?thesis .
qed

lemma sub_add_r: "sub x (add y z) = add (sub x z) (neg y)"
proof -
  have "sub x (add y z) = add x (neg (add y z))" by (rule sub_add_opp)
  also have "... = add x (add (neg y) (neg z))"
    using neg_add_distr[of y z] by simp
  also have "... = add (neg y) (add x (neg z))" by (rule add_permut)
  also have "... = add (add x (neg z)) (neg y)" by (rule add_commut)
  also have "... = add (sub x z) (neg y)" using sub_add_opp[of x z] by simp
  finally show ?thesis .
qed

lemma sub_shifted: "sub (add x z) (add y z) = sub x y"
proof -
  have "sub (add x z) (add y z) = add (add x z) (neg (add y z))"
    by (rule sub_add_opp)
  also have "... = add (add x z) (add (neg y) (neg z))"
    using neg_add_distr[of y z] by simp
  also have "... = add x (add z (add (neg y) (neg z)))"
    by (rule add_assoc)
  also have "... = add x (add (neg y) (add z (neg z)))"
    using add_assoc add_commut by (metis add_permut)
  also have "... = add x (neg y)"
    using add_neg_zero[of z] add_zero[of "neg y"] by simp
  also have "... = sub x y" by (rule sym, rule sub_add_opp)
  finally show ?thesis .
qed

lemma sub_signed: "sub x y = repr (signed x - signed y)"
proof -
  have related: "eqm (unsigned x - unsigned y) (signed x - signed y)"
    by (rule eqm_sub; rule eqm_sym; rule eqm_signed_unsigned)
  show ?thesis unfolding sub_def by (rule eqm_samerepr[OF related])
qed

lemma unsigned_sub_borrow:
  "unsigned (sub x y) =
    unsigned x - unsigned y + unsigned (sub_borrow x y zero) * modulus"
proof -
  let ?d = "unsigned x - unsigned y"
  have x_range: "0 \<le> unsigned x" "unsigned x < modulus"
    using unsigned_range[of x] by auto
  have y_range: "0 \<le> unsigned y" "unsigned y < modulus"
    using unsigned_range[of y] by auto
  show ?thesis
  proof (cases "?d < 0")
    case True
    have diff_mod: "?d mod modulus = ?d + modulus"
      by (rule int_mod_pos_eq[of ?d modulus "-1" "?d+modulus"])
        (use x_range y_range True modulus_pos in linarith)+
    show ?thesis
      using True diff_mod
      by (simp add: sub_def sub_borrow_def unsigned_repr_eq unsigned_zero unsigned_one)
  next
    case False
    have diff_mod: "?d mod modulus = ?d"
      by (rule mod_pos_pos_trivial) (use x_range y_range False in linarith)+
    show ?thesis
      using False diff_mod
      by (simp add: sub_def sub_borrow_def unsigned_repr_eq unsigned_zero)
  qed
qed

lemma mul_commut: "mul x y = mul y x"
  by (simp add: mul_def mult.commute)

lemma mul_zero: "mul x zero = zero"
proof -
  have "mul x zero = repr (unsigned x * unsigned zero)"
    by (simp add: mul_def)
  also have "... = repr 0" using unsigned_zero by simp
  also have "... = zero" by (simp add: zero_def)
  finally show ?thesis .
qed

lemma mul_one: "mul x one = x"
proof -
  have "mul x one = repr (unsigned x * unsigned one)"
    by (simp add: mul_def)
  also have "... = repr (unsigned x)" using unsigned_one by simp
  also have "... = x" by (rule repr_unsigned)
  finally show ?thesis .
qed

lemma mul_mone: "mul x mone = neg x"
proof -
  have product_related:
      "eqm (unsigned x * unsigned mone) (- unsigned x)"
  proof -
    have mone_value: "unsigned mone = modulus - 1" by (rule unsigned_mone)
    have congruent:
        "eqm (unsigned x * (modulus-1)) (- unsigned x)"
      unfolding eqm_def Zbits.eqmod_def
      by (intro exI[of _ "unsigned x"]) (simp add: algebra_simps)
    show ?thesis using mone_value congruent by simp
  qed
  show ?thesis unfolding mul_def neg_def
    by (rule eqm_samerepr[OF product_related])
qed

lemma mul_assoc: "mul (mul x y) z = mul x (mul y z)"
proof (rule intval_inj)
  show "intval (mul (mul x y) z) = intval (mul x (mul y z))"
    by (simp add: mul_def unsigned_def[symmetric] unsigned_repr_eq mod_simps ac_simps)
qed

lemma mul_add_distr_l:
  "mul (add x y) z = add (mul x z) (mul y z)"
proof (rule intval_inj)
  show "intval (mul (add x y) z) = intval (add (mul x z) (mul y z))"
    by (simp add: mul_def add_def unsigned_def[symmetric] unsigned_repr_eq
        mod_simps algebra_simps)
qed

lemma mul_add_distr_r:
  "mul x (add y z) = add (mul x y) (mul x z)"
proof -
  have "mul x (add y z) = mul (add y z) x" by (rule mul_commut)
  also have "... = add (mul y x) (mul z x)" by (rule mul_add_distr_l)
  also have "... = add (mul x y) (mul x z)"
    using mul_commut[of y x] mul_commut[of z x] by simp
  finally show ?thesis .
qed

lemma neg_mul_distr_l: "neg (mul x y) = mul (neg x) y"
proof -
  have normalized_product:
      "eqm (- unsigned (repr (unsigned x * unsigned y)))
        (- (unsigned x * unsigned y))"
    by (rule eqm_neg, rule eqm_sym, rule eqm_unsigned_repr)
  have normalized_left:
      "eqm ((- unsigned x) * unsigned y)
        (unsigned (repr (- unsigned x)) * unsigned y)"
    by (rule eqm_mult[OF eqm_unsigned_repr eqm_refl])
  have algebra: "- (unsigned x * unsigned y) = (- unsigned x) * unsigned y"
    by (simp add: algebra_simps)
  have related:
      "eqm (- unsigned (repr (unsigned x * unsigned y)))
        (unsigned (repr (- unsigned x)) * unsigned y)"
    by (rule eqm_trans[OF normalized_product], subst algebra,
        rule normalized_left)
  show ?thesis unfolding neg_def mul_def
    by (rule eqm_samerepr[OF related])
qed

lemma neg_mul_distr_r: "neg (mul x y) = mul x (neg y)"
proof -
  have "neg (mul x y) = neg (mul y x)" using mul_commut[of x y] by simp
  also have "... = mul (neg y) x" by (rule neg_mul_distr_l)
  also have "... = mul x (neg y)" by (rule mul_commut)
  finally show ?thesis .
qed

lemma mul_signed: "mul x y = repr (signed x * signed y)"
proof -
  have "eqm (unsigned x * unsigned y) (signed x * signed y)"
    by (rule eqm_mult; rule eqm_sym; rule eqm_signed_unsigned)
  then show ?thesis by (simp add: mul_def eqm_samerepr)
qed

lemma modu_divu_Euclid:
  assumes "y \<noteq> zero"
  shows "x = add (mul (divu x y) y) (modu x y)"
proof -
  let ?q = "unsigned x div unsigned y"
  let ?r = "unsigned x mod unsigned y"
  have div_related: "eqm (unsigned (divu x y)) ?q"
    unfolding divu_def by (rule eqm_sym, rule eqm_unsigned_repr)
  have product_raw:
      "eqm (unsigned (divu x y) * unsigned y) (?q * unsigned y)"
    by (rule eqm_mult[OF div_related eqm_refl])
  have product_related:
      "eqm (unsigned (mul (divu x y) y)) (?q * unsigned y)"
    unfolding mul_def by (rule eqm_unsigned_repr_l[OF product_raw])
  have remainder_related: "eqm (unsigned (modu x y)) ?r"
    unfolding modu_def by (rule eqm_sym, rule eqm_unsigned_repr)
  have sum_raw:
      "eqm
        (unsigned (mul (divu x y) y) + unsigned (modu x y))
        (?q * unsigned y + ?r)"
    by (rule eqm_add[OF product_related remainder_related])
  have sum_related:
      "eqm (unsigned (add (mul (divu x y) y) (modu x y)))
        (?q * unsigned y + ?r)"
    unfolding add_def by (rule eqm_unsigned_repr_l[OF sum_raw])
  have rhs:
      "add (mul (divu x y) y) (modu x y) = repr (?q * unsigned y + ?r)"
  proof -
    have representation:
        "repr (unsigned (add (mul (divu x y) y) (modu x y))) =
         repr (?q * unsigned y + ?r)"
      by (rule eqm_samerepr[OF sum_related])
    show ?thesis using representation by (simp add: repr_unsigned)
  qed
  have recomposed: "?q * unsigned y + ?r = unsigned x"
    by (rule div_mult_mod_eq)
  show ?thesis using rhs recomposed repr_unsigned by simp
qed

lemma modu_divu:
  assumes "y \<noteq> zero"
  shows "modu x y = sub x (mul (divu x y) y)"
proof -
  have decomposition:
      "x = add (mul (divu x y) y) (modu x y)"
    by (rule modu_divu_Euclid[OF assms])
  have rearranged:
      "sub x (mul (divu x y) y) = modu x y"
  proof -
    have "sub x (mul (divu x y) y) =
        sub (add (mul (divu x y) y) (modu x y)) (mul (divu x y) y)"
      using decomposition by simp
    also have "... = add (sub (mul (divu x y) y) (mul (divu x y) y)) (modu x y)"
      by (rule sub_add_l)
    also have "... = modu x y" by (simp add: sub_idem add_zero_l)
    finally show ?thesis .
  qed
  show ?thesis by (rule sym, rule rearranged)
qed

lemma mods_divs_Euclid:
  "x = add (mul (divs x y) y) (mods x y)"
proof -
  let ?q = "zquot (signed x) (signed y)"
  let ?r = "zrem (signed x) (signed y)"
  have div_related: "eqm (unsigned (divs x y)) ?q"
    unfolding divs_def by (rule eqm_sym, rule eqm_unsigned_repr)
  have divisor_related: "eqm (unsigned y) (signed y)"
    by (rule eqm_sym, rule eqm_signed_unsigned)
  have product_raw:
      "eqm (unsigned (divs x y) * unsigned y) (?q * signed y)"
    by (rule eqm_mult[OF div_related divisor_related])
  have product_related:
      "eqm (unsigned (mul (divs x y) y)) (?q * signed y)"
    unfolding mul_def by (rule eqm_unsigned_repr_l[OF product_raw])
  have remainder_related: "eqm (unsigned (mods x y)) ?r"
    unfolding mods_def by (rule eqm_sym, rule eqm_unsigned_repr)
  have sum_raw:
      "eqm
        (unsigned (mul (divs x y) y) + unsigned (mods x y))
        (?q * signed y + ?r)"
    by (rule eqm_add[OF product_related remainder_related])
  have sum_normalized:
      "eqm (unsigned (add (mul (divs x y) y) (mods x y)))
        (?q * signed y + ?r)"
    unfolding add_def by (rule eqm_unsigned_repr_l[OF sum_raw])
  have recomposed: "?q * signed y + ?r = signed x"
    by (rule zquot_rem_recompose)
  have sum_signed:
      "eqm (unsigned (add (mul (divs x y) y) (mods x y))) (signed x)"
    using sum_normalized recomposed by simp
  have sum_unsigned:
      "eqm (unsigned (add (mul (divs x y) y) (mods x y))) (unsigned x)"
    by (rule eqm_trans[OF sum_signed eqm_signed_unsigned])
  have representation:
      "repr (unsigned (add (mul (divs x y) y) (mods x y))) =
       repr (unsigned x)"
    by (rule eqm_samerepr[OF sum_unsigned])
  show ?thesis using representation by (simp add: repr_unsigned)
qed

lemma mods_divs:
  "mods x y = sub x (mul (divs x y) y)"
proof -
  have decomposition: "x = add (mul (divs x y) y) (mods x y)"
    by (rule mods_divs_Euclid)
  have rearranged: "sub x (mul (divs x y) y) = mods x y"
  proof -
    have "sub x (mul (divs x y) y) =
        sub (add (mul (divs x y) y) (mods x y)) (mul (divs x y) y)"
      using decomposition by simp
    also have "... = add (sub (mul (divs x y) y) (mul (divs x y) y)) (mods x y)"
      by (rule sub_add_l)
    also have "... = mods x y" by (simp add: sub_idem add_zero_l)
    finally show ?thesis .
  qed
  show ?thesis by (rule sym, rule rearranged)
qed

lemma divu_one: "divu x one = x"
  by (simp add: divu_def unsigned_one repr_unsigned)

lemma divs_one:
  assumes "1 < zwordsize"
  shows "divs x one = x"
proof -
  have one_signed: "signed one = 1" by (rule signed_one[OF assms])
  have quotient: "zquot (signed x) 1 = signed x"
    by (simp add: zquot_def signed_divide_int_def sgn_mult_abs abs_mult_sgn)
  show ?thesis unfolding divs_def one_signed quotient
    by (rule repr_signed)
qed

lemma modu_one: "modu x one = zero"
  by (simp add: modu_def unsigned_one zero_def)

lemma divs_mone: "divs x mone = neg x"
proof -
  have quotient: "zquot (signed x) (-1) = - signed x"
    by (simp add: zquot_def signed_divide_int_def sgn_mult_abs abs_mult_sgn algebra_simps)
  have related: "eqm (- signed x) (- unsigned x)"
    by (rule eqm_neg[OF eqm_signed_unsigned])
  have representations: "repr (- signed x) = repr (- unsigned x)"
    by (rule eqm_samerepr[OF related])
  show ?thesis
    unfolding divs_def neg_def signed_mone quotient using representations by simp
qed

lemma mods_mone: "mods x mone = zero"
proof -
  have quotient: "zquot (signed x) (-1) = - signed x"
    by (simp add: zquot_def signed_divide_int_def sgn_mult_abs abs_mult_sgn algebra_simps)
  have remainder: "zrem (signed x) (-1) = 0"
    by (simp add: zrem_as_difference quotient)
  show ?thesis by (simp add: mods_def signed_mone remainder zero_def)
qed

lemma divmodu2_divu_modu:
  assumes "d \<noteq> zero"
  shows "divmodu2 zero n d = Some (divu n d, modu n d)"
proof -
  have divisor_nonzero: "unsigned d \<noteq> 0"
  proof
    assume "unsigned d = 0"
    then have "d = repr 0" using repr_unsigned[of d] by simp
    then show False using assms by (simp add: zero_def)
  qed
  have divisor_positive: "0 < unsigned d"
    using unsigned_range[of d] divisor_nonzero by linarith
  have numerator_nonnegative: "0 \<le> unsigned n"
    using unsigned_range[of n] by simp
  have quotient_le_numerator: "unsigned n div unsigned d \<le> unsigned n"
  proof (cases "unsigned n = 0")
    case True
    then show ?thesis by simp
  next
    case False
    then have "0 < unsigned n" using numerator_nonnegative by simp
    then show ?thesis by (rule int_div_le_self)
  qed
  have quotient_bound: "unsigned n div unsigned d \<le> max_unsigned"
    using quotient_le_numerator unsigned_range_2[of n] by linarith
  show ?thesis
    unfolding divmodu2_def divu_def modu_def
    using assms quotient_bound
    by (simp add: unsigned_zero Let_def)
qed

lemma unsigned_signed:
  "unsigned n = (if lt n zero then signed n + modulus else signed n)"
proof (cases "unsigned n < half_modulus")
  case True
  have nonnegative: "0 \<le> unsigned n" using unsigned_range[of n] by simp
  have signed_value: "signed n = unsigned n"
    using True by (simp add: signed_def)
  have not_negative: "\<not> lt n zero"
    using nonnegative signed_value by (simp add: lt_def signed_zero)
  show ?thesis using signed_value not_negative by simp
next
  case False
  have below_modulus: "unsigned n < modulus" using unsigned_range[of n] by simp
  have signed_value: "signed n = unsigned n - modulus"
    using False by (simp add: signed_def)
  have negative: "lt n zero"
    using below_modulus signed_value by (simp add: lt_def signed_zero)
  show ?thesis using signed_value negative by simp
qed

theorem divmods2_divs_mods:
  assumes divisor_nonzero: "d \<noteq> zero"
    and exceptional_excluded: "n \<noteq> repr min_signed \<or> d \<noteq> mone"
  shows "divmods2 (if lt n zero then mone else zero) n d =
    Some (divs n d, mods n d)"
proof -
  let ?high = "if lt n zero then mone else zero"
  let ?N = "signed ?high * modulus + unsigned n"
  let ?D = "signed d"
  let ?Q = "zquot ?N ?D"
  let ?R = "zrem ?N ?D"
  have D_nonzero: "?D \<noteq> 0"
  proof
    assume D_zero: "?D = 0"
    have "d = repr ?D" using repr_signed[of d] by simp
    also have "... = zero" using D_zero by (simp add: zero_def)
    finally show False using divisor_nonzero by contradiction
  qed
  have N_value: "?N = signed n"
  proof (cases "lt n zero")
    case True
    show ?thesis using unsigned_signed[of n] True signed_mone
      by (simp add: half_modulus_modulus)
  next
    case False
    show ?thesis using unsigned_signed[of n] False signed_zero by simp
  qed
  have N_range: "min_signed \<le> ?N" "?N \<le> max_signed"
    using signed_range[of n] N_value by auto
  have quotient_range: "min_signed \<le> ?Q \<and> ?Q \<le> max_signed"
  proof (cases "?D = 1")
    case True
    have quotient: "?Q = ?N"
      using True by (simp add: zquot_def signed_divide_int_def sgn_mult_abs)
    have range_pair: "min_signed \<le> ?Q \<and> ?Q \<le> max_signed"
      using N_range quotient by simp
    show ?thesis by (rule range_pair)
  next
    case False
    have D_not_one: "?D \<noteq> 1" using False .
    show ?thesis
    proof (cases "?D = -1")
      case True
      have N_not_min: "?N \<noteq> min_signed"
      proof
        assume N_min: "?N = min_signed"
        have n_min: "n = repr min_signed"
          using repr_signed[of n] N_value N_min by simp
        have d_mone: "d = mone"
        proof -
          have "d = repr (signed d)" using repr_signed[of d] by simp
          also have "... = repr (-1)" using True by simp
          also have "... = mone" by (simp add: mone_def)
          finally show ?thesis .
        qed
        show False using exceptional_excluded n_min d_mone by blast
      qed
      have quotient: "?Q = -?N"
        using True by (simp add: zquot_def signed_divide_int_def abs_mult_sgn sgn_mult_abs)
      have strict_lower: "min_signed < ?N"
        using N_range N_not_min by linarith
      have range_pair: "min_signed \<le> ?Q \<and> ?Q \<le> max_signed"
        using N_range strict_lower quotient half_modulus_modulus
        by (simp add: min_signed_def max_signed_def; linarith)
      show ?thesis by (rule range_pair)
    next
      case False
      have D_not_minus_one: "?D \<noteq> -1" using False .
      have abs_D_at_least_two: "2 \<le> \<bar>?D\<bar>"
      proof (cases "?D < 0")
        case True
        have "?D \<le> -2" using True D_not_minus_one by linarith
        then show ?thesis by simp
      next
        case False
        have D_positive: "0 < ?D" using False D_nonzero by linarith
        have "2 \<le> ?D" using D_positive D_not_one by linarith
        then show ?thesis by simp
      qed
      let ?A = "\<bar>?N\<bar>"
      let ?B = "\<bar>?D\<bar>"
      let ?q = "?A div ?B"
      have A_nonnegative: "0 \<le> ?A" by simp
      have A_upper: "?A \<le> half_modulus"
        using N_range by (simp add: min_signed_def max_signed_def abs_le_iff)
      have B_positive: "0 < ?B" using abs_D_at_least_two by linarith
      have q_nonnegative: "0 \<le> ?q"
      proof -
        have quotient_nonnegative_iff: "0 \<le> ?q \<longleftrightarrow> 0 \<le> ?A"
          by (rule pos_imp_zdiv_nonneg_iff[OF B_positive])
        show ?thesis using quotient_nonnegative_iff A_nonnegative by simp
      qed
      have remainder_nonnegative: "0 \<le> ?A mod ?B"
        using B_positive by simp
      have recomposed: "?q * ?B + ?A mod ?B = ?A"
        by (rule div_mult_mod_eq)
      have q_product_le: "?q * ?B \<le> ?A"
        using recomposed remainder_nonnegative by linarith
      have q_below_half: "?q < half_modulus"
      proof (rule ccontr)
        assume "\<not> ?q < half_modulus"
        then have half_le_q: "half_modulus \<le> ?q" by simp
        have product_lower: "half_modulus * 2 \<le> ?q * ?B"
          by (rule mult_mono[OF half_le_q abs_D_at_least_two])
            (use half_modulus_pos q_nonnegative in simp_all)
        show False using product_lower q_product_le A_upper half_modulus_pos
          by linarith
      qed
      have abs_quotient: "\<bar>?Q\<bar> = ?q"
      proof (cases "?N = 0")
        case True
        show ?thesis using True by (simp add: zquot_def signed_divide_int_def)
      next
        case False
        have abs_sign_N: "\<bar>sgn ?N\<bar> = 1" using False by simp
        have abs_sign_D: "\<bar>sgn ?D\<bar> = 1" using D_nonzero by simp
        show ?thesis using abs_sign_N abs_sign_D q_nonnegative
          by (simp add: zquot_def signed_divide_int_def abs_mult)
      qed
      have quotient_abs_bound: "\<bar>?Q\<bar> < half_modulus"
        using abs_quotient q_below_half by simp
      have range_pair: "min_signed \<le> ?Q \<and> ?Q \<le> max_signed"
        using quotient_abs_bound
        by (simp add: min_signed_def max_signed_def abs_less_iff; linarith)
      show ?thesis by (rule range_pair)
    qed
  qed
  show ?thesis
    unfolding divmods2_def divs_def mods_def Let_def
    using divisor_nonzero quotient_range N_value
    by simp
qed

definition testbit :: "'w Make.int \<Rightarrow> int \<Rightarrow> bool" where
  "testbit x i = Ztestbit (unsigned x) i"

lemma testbit_repr:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit (repr z) i = Ztestbit z i"
  unfolding testbit_def
  by (rule same_bits_eqm[OF eqm_sym[OF eqm_unsigned_repr] assms])

lemma same_bits_eq:
  assumes "\<And>i. 0 \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
    testbit x i = testbit y i"
  shows "x = y"
proof -
  have "eqm (unsigned x) (unsigned y)"
  proof (rule eqm_same_bits)
    fix i
    assume "0 \<le> i" "i < zwordsize"
    then show "Ztestbit (unsigned x) i = Ztestbit (unsigned y) i"
      using assms[of i] by (simp add: testbit_def)
  qed
  then have "repr (unsigned x) = repr (unsigned y)" by (rule eqm_samerepr)
  then show ?thesis by (simp add: repr_unsigned)
qed

lemma bits_above:
  assumes "zwordsize \<le> i"
  shows "\<not> testbit x i"
proof -
  have modulus_power: "modulus = two_power_nat wordsize"
    by (simp add: modulus_def two_power_nat_def)
  have range:
      "0 \<le> unsigned x \<and> unsigned x < two_power_nat wordsize"
    using unsigned_range[of x] modulus_power by simp
  have x_nonnegative: "0 \<le> unsigned x" using range by simp
  have x_below: "unsigned x < two_power_nat wordsize" using range by simp
  have index: "int wordsize \<le> i" using assms by (simp add: zwordsize_def)
  show ?thesis unfolding testbit_def
    by (rule Zbits.Ztestbit_above[OF x_nonnegative x_below index])
qed

lemma bits_below:
  assumes "i < 0"
  shows "\<not> testbit x i"
  using assms by (simp add: testbit_def Ztestbit_def)

lemma bits_zero: "\<not> testbit zero i"
  by (simp add: testbit_def unsigned_zero Ztestbit_0)

lemma bits_one:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit one i \<longleftrightarrow> i = 0"
  unfolding one_def
  using testbit_repr[OF assms, of 1] Zbits.Ztestbit_1[of i] by simp

lemma bits_mone:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit mone i"
  unfolding mone_def
  by (simp add: testbit_repr[OF assms] Ztestbit_m1 assms)

lemma sign_bit_of_unsigned:
  "testbit x (zwordsize-1) = (\<not> unsigned x < half_modulus)"
proof -
  let ?n = "wordsize - 1"
  have successor: "Suc ?n = wordsize" using wordsize_nat_pos by simp
  have index: "zwordsize - 1 = int ?n"
    using wordsize_pos by (simp add: zwordsize_def)
  have modulus_power: "modulus = (2::int)^wordsize"
    by (simp add: modulus_def)
  have power_step: "(2::int)^wordsize = 2 * (2::int)^?n"
  proof -
    have "(2::int)^wordsize = (2::int)^Suc ?n"
      by (rule sym, rule arg_cong[OF successor])
    also have "... = 2 * (2::int)^?n"
      by (simp add: power_Suc mult.commute)
    finally show ?thesis .
  qed
  have half: "half_modulus = two_power_nat ?n"
    using half_modulus_modulus modulus_power power_step
    by (simp add: two_power_nat_def; linarith)
  have range:
      "0 \<le> unsigned x \<and> unsigned x < two_power_nat (Suc ?n)"
    using unsigned_range[of x] successor
    by (simp add: modulus_def two_power_nat_def)
  have unsigned_nonnegative: "0 \<le> unsigned x" using range by simp
  have unsigned_below: "unsigned x < two_power_nat (Suc ?n)" using range by simp
  show ?thesis unfolding testbit_def index half
    by (rule Zbits.Zsign_bit[OF unsigned_nonnegative unsigned_below])
qed

lemma bits_signed:
  assumes "0 \<le> i"
  shows "Ztestbit (signed x) i =
    testbit x (if i < zwordsize then i else zwordsize-1)"
proof (cases "i < zwordsize")
  case True
  show ?thesis
    unfolding testbit_def
    using same_bits_eqm[OF eqm_signed_unsigned assms True] True by simp
next
  case False
  note index_not_below = False
  show ?thesis
  proof (cases "unsigned x < half_modulus")
    case True
    have signed_eq: "signed x = unsigned x" using True by (simp add: signed_def)
    have "\<not> Ztestbit (unsigned x) i"
      unfolding testbit_def[symmetric]
      by (rule bits_above) (use index_not_below in simp)
    moreover have "\<not> testbit x (zwordsize-1)"
      using sign_bit_of_unsigned True by simp
    ultimately show ?thesis using index_not_below signed_eq by simp
  next
    case False
    have signed_eq: "signed x = unsigned x - modulus"
      using False by (simp add: signed_def)
    have signed_range_neg:
        "- two_power_nat wordsize \<le> signed x \<and> signed x < 0"
      using unsigned_range[of x] signed_eq
      by (simp add: modulus_def two_power_nat_def; linarith)
    have signed_lower: "- two_power_nat wordsize \<le> signed x"
      using signed_range_neg by simp
    have signed_negative: "signed x < 0" using signed_range_neg by simp
    have index: "int wordsize \<le> i"
      using index_not_below by (simp add: zwordsize_def)
    have "Ztestbit (signed x) i"
      by (rule Zbits.Ztestbit_above_neg[OF signed_lower signed_negative index])
    moreover have "testbit x (zwordsize-1)"
      using sign_bit_of_unsigned False by simp
    ultimately show ?thesis using index_not_below by simp
  qed
qed

lemma bits_le:
  assumes included:
    "\<And>i. 0 \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
      testbit x i \<Longrightarrow> testbit y i"
  shows "unsigned x \<le> unsigned y"
proof (rule Zbits.Ztestbit_le)
  show "0 \<le> unsigned y" using unsigned_range[of y] by simp
next
  fix i
  assume i_nonnegative: "0 \<le> i" and x_bit: "Ztestbit (unsigned x) i"
  show "Ztestbit (unsigned y) i"
  proof (cases "i < zwordsize")
    case True
    show ?thesis using included[OF i_nonnegative True] x_bit
      by (simp add: testbit_def)
  next
    case False
    have "\<not> testbit x i" by (rule bits_above) (use False in simp)
    then show ?thesis using x_bit by (simp add: testbit_def)
  qed
qed

unbundle bit_operations_syntax

lemma bits_and:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit (and x y) i = (testbit x i \<and> testbit y i)"
  unfolding and_def
  using testbit_repr[of i "unsigned x AND unsigned y"] assms
  by (simp add: bit_and_int_iff testbit_def Ztestbit_def)

lemma bits_or:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit (or x y) i = (testbit x i \<or> testbit y i)"
  unfolding or_def
  using testbit_repr[of i "unsigned x OR unsigned y"] assms
  by (simp add: bit_or_int_iff testbit_def Ztestbit_def)

lemma bits_xor:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit (xor x y) i = (testbit x i \<noteq> testbit y i)"
  unfolding xor_def
  using testbit_repr[of i "unsigned x XOR unsigned y"] assms
  by (simp add: xor_int.bit_iff testbit_def Ztestbit_def)

lemma bits_not:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit (not x) i = (\<not> testbit x i)"
  unfolding not_def
  using bits_xor[of i x mone] bits_mone[of i] assms by simp

unbundle no bit_operations_syntax

lemma and_commut: "and x y = and y x"
  by (rule same_bits_eq; simp add: bits_and; blast)

lemma and_assoc: "and (and x y) z = and x (and y z)"
  by (rule same_bits_eq; simp add: bits_and; blast)

lemma and_zero: "and x zero = zero"
  by (rule same_bits_eq; simp add: bits_and bits_zero; blast)

lemma and_zero_l: "and zero x = zero"
  using and_commut and_zero by metis

lemma and_mone: "and x mone = x"
  by (rule same_bits_eq; simp add: bits_and bits_mone; blast)

lemma and_mone_l: "and mone x = x"
  using and_commut and_mone by metis

lemma and_idem: "and x x = x"
  by (rule same_bits_eq; simp add: bits_and; blast)

lemma or_commut: "or x y = or y x"
  by (rule same_bits_eq; simp add: bits_or; blast)

lemma or_assoc: "or (or x y) z = or x (or y z)"
  by (rule same_bits_eq; simp add: bits_or; blast)

lemma or_zero: "or x zero = x"
  by (rule same_bits_eq; simp add: bits_or bits_zero; blast)

lemma or_zero_l: "or zero x = x"
  using or_commut or_zero by metis

lemma or_mone: "or x mone = mone"
  by (rule same_bits_eq; simp add: bits_or bits_mone; blast)

lemma or_idem: "or x x = x"
  by (rule same_bits_eq; simp add: bits_or; blast)

lemma and_or_distrib:
  "and x (or y z) = or (and x y) (and x z)"
  by (rule same_bits_eq; simp add: bits_and bits_or; blast)

lemma and_or_distrib_l:
  "and (or x y) z = or (and x z) (and y z)"
  using and_commut and_or_distrib by metis

lemma or_and_distrib:
  "or x (and y z) = and (or x y) (or x z)"
  by (rule same_bits_eq; simp add: bits_and bits_or; blast)

lemma or_and_distrib_l:
  "or (and x y) z = and (or x z) (or y z)"
  using or_commut or_and_distrib by metis

lemma and_or_absorb: "and x (or x y) = x"
  by (rule same_bits_eq; simp add: bits_and bits_or; blast)

lemma or_and_absorb: "or x (and x y) = x"
  by (rule same_bits_eq; simp add: bits_and bits_or; blast)

lemma xor_commut: "xor x y = xor y x"
  by (rule same_bits_eq; simp add: bits_xor; blast)

lemma xor_assoc: "xor (xor x y) z = xor x (xor y z)"
  by (rule same_bits_eq; simp add: bits_xor; blast)

lemma xor_zero: "xor x zero = x"
  by (rule same_bits_eq; simp add: bits_xor bits_zero; blast)

lemma xor_zero_l: "xor zero x = x"
  using xor_commut xor_zero by metis

lemma xor_idem: "xor x x = zero"
  by (rule same_bits_eq; simp add: bits_xor bits_zero; blast)

lemma xor_zero_one: "xor zero one = one"
  by (simp add: xor_commut xor_zero)

lemma xor_one_one: "xor one one = zero"
  by (rule xor_idem)

lemma xor_zero_equal:
  assumes "xor x y = zero"
  shows "x = y"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have xor_false: "\<not> testbit (xor x y) i"
    using assms bits_zero[of i] by simp
  show "testbit x i = testbit y i"
    using bits_xor[OF range] xor_false by blast
qed

lemma xor_is_zero: "eq (xor x y) zero = eq x y"
proof (cases "x = y")
  case True
  then show ?thesis by (simp add: eq_def xor_idem unsigned_zero)
next
  case False
  have "xor x y \<noteq> zero" using xor_zero_equal False by blast
  then show ?thesis using False
    by (simp add: eq_def word_uint_eq_iff unsigned_def intval_def)
qed

lemma and_xor_distrib:
  "and x (xor y z) = xor (and x y) (and x z)"
  by (rule same_bits_eq; simp add: bits_and bits_xor; blast)

lemma and_le: "unsigned (and x y) \<le> unsigned x"
proof (rule bits_le)
  fix i
  assume range: "0 \<le> i" "i < zwordsize" and bit: "testbit (and x y) i"
  show "testbit x i" using bits_and[OF range] bit by simp
qed

lemma or_le: "unsigned x \<le> unsigned (or x y)"
proof (rule bits_le)
  fix i
  assume range: "0 \<le> i" "i < zwordsize" and bit: "testbit x i"
  show "testbit (or x y) i" using bits_or[OF range] bit by simp
qed

lemma not_involutive: "not (not x) = x"
  by (rule same_bits_eq; simp add: bits_not; blast)

lemma not_zero: "not zero = mone"
  by (rule same_bits_eq; simp add: bits_not bits_zero bits_mone; blast)

lemma not_mone: "not mone = zero"
  by (rule same_bits_eq; simp add: bits_not bits_zero bits_mone; blast)

lemma not_or_and_not: "not (or x y) = and (not x) (not y)"
  by (rule same_bits_eq; simp add: bits_not bits_or bits_and; blast)

lemma not_and_or_not: "not (and x y) = or (not x) (not y)"
  by (rule same_bits_eq; simp add: bits_not bits_or bits_and; blast)

lemma and_not_self: "and x (not x) = zero"
  by (rule same_bits_eq; simp add: bits_not bits_and bits_zero; blast)

lemma or_not_self: "or x (not x) = mone"
  by (rule same_bits_eq; simp add: bits_not bits_or bits_mone; blast)

lemma xor_not_self: "xor x (not x) = mone"
  by (rule same_bits_eq; simp add: bits_not bits_xor bits_mone; blast)

lemma not_repr_complement:
  "not x = repr (- unsigned x - 1)"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have lhs: "testbit (not x) i = (\<not> testbit x i)"
    by (rule bits_not[OF range])
  have rhs:
      "testbit (repr (- unsigned x - 1)) i =
       Ztestbit (- unsigned x - 1) i"
    by (rule testbit_repr[OF range])
  have complement:
      "Ztestbit (- unsigned x - 1) i = (\<not> Ztestbit (unsigned x) i)"
    by (rule Zbits.Z_one_complement[OF range(1)])
  show "testbit (not x) i = testbit (repr (- unsigned x - 1)) i"
    using lhs rhs complement by (simp add: testbit_def)
qed

lemma unsigned_not:
  "unsigned (not x) = max_unsigned - unsigned x"
proof -
  have x_range: "0 \<le> unsigned x" "unsigned x < modulus"
    using unsigned_range[of x] by auto
  have complement_mod:
      "(- unsigned x - 1) mod modulus = max_unsigned - unsigned x"
    by (rule int_mod_pos_eq[of "- unsigned x - 1" modulus "-1"
          "max_unsigned - unsigned x"])
      (use x_range modulus_pos in \<open>simp add: max_unsigned_def; linarith\<close>)+
  show ?thesis using not_repr_complement[of x]
    by (simp add: unsigned_repr_eq complement_mod)
qed

lemma not_neg: "not x = add (neg x) mone"
proof -
  have neg_related: "eqm (- unsigned x) (unsigned (neg x))"
    unfolding neg_def by (rule eqm_unsigned_repr)
  have mone_related: "eqm (-1) (unsigned mone)"
    unfolding mone_def by (rule eqm_unsigned_repr)
  have sum_related:
      "eqm (- unsigned x - 1) (unsigned (neg x) + unsigned mone)"
  proof -
    have "eqm ((- unsigned x) + (-1))
        (unsigned (neg x) + unsigned mone)"
      by (rule eqm_add[OF neg_related mone_related])
    then show ?thesis by simp
  qed
  have rhs: "repr (- unsigned x - 1) = add (neg x) mone"
    unfolding add_def by (rule eqm_samerepr[OF sum_related])
  show ?thesis using not_repr_complement[of x] rhs by simp
qed

lemma neg_one: "neg one = mone"
  by (simp add: neg_def unsigned_one mone_def)

lemma add_mone_one: "add mone one = zero"
proof -
  have "add mone one = add one mone" by (rule add_commut)
  also have "... = add one (neg one)" using neg_one by simp
  also have "... = zero" by (rule add_neg_zero)
  finally show ?thesis .
qed

lemma neg_not: "neg x = add (not x) one"
proof -
  have "add (not x) one = add (add (neg x) mone) one"
    using not_neg[of x] by simp
  also have "... = add (neg x) (add mone one)" by (rule add_assoc)
  also have "... = neg x" by (simp add: add_mone_one add_zero)
  finally show ?thesis by (rule sym)
qed

lemma sub_add_not:
  "sub x y = add (add x (not y)) one"
proof -
  have "sub x y = add x (neg y)" by (rule sub_add_opp)
  also have "... = add x (add (not y) one)" using neg_not[of y] by simp
  also have "... = add (add x (not y)) one" by (rule sym, rule add_assoc)
  finally show ?thesis .
qed

lemma sub_add_not_3:
  assumes "b = zero \<or> b = one"
  shows "sub (sub x y) b = add (add x (not y)) (xor b one)"
proof -
  from assms show ?thesis
  proof
    assume b_zero: "b = zero"
    then show ?thesis
      using sub_add_not[of x y]
      by (simp add: sub_zero_l xor_zero_one)
  next
    assume b_one: "b = one"
    have one_mone: "add one mone = zero"
      using add_commut[of one mone] add_mone_one by simp
    have "sub (sub x y) b = sub (sub x y) one" using b_one by simp
    also have "... = add (sub x y) (neg one)" by (rule sub_add_opp)
    also have "... = add (sub x y) mone" using neg_one by simp
    also have "... = add (add (add x (not y)) one) mone"
      using sub_add_not[of x y] by simp
    also have "... = add (add x (not y)) (add one mone)" by (rule add_assoc)
    also have "... = add x (not y)" by (simp add: one_mone add_zero)
    also have "... = add (add x (not y)) (xor b one)"
      using b_one by (simp add: xor_idem add_zero)
    finally show ?thesis .
  qed
qed

lemma sub_borrow_add_carry:
  assumes "b = zero \<or> b = one"
  shows "sub_borrow x y b = xor (add_carry x (not y) (xor b one)) one"
proof -
  have x_range: "0 \<le> unsigned x" "unsigned x < modulus"
    using unsigned_range[of x] by auto
  have y_range: "0 \<le> unsigned y" "unsigned y < modulus"
    using unsigned_range[of y] by auto
  from assms show ?thesis
  proof
    assume b_zero: "b = zero"
    show ?thesis
    proof (cases "unsigned x - unsigned y < 0")
      case True
      have carry_test:
          "unsigned x + (max_unsigned - unsigned y) + 1 < modulus"
        using True by (simp add: max_unsigned_def; linarith)
      show ?thesis using b_zero True carry_test
        by (simp add: sub_borrow_def add_carry_def unsigned_not
            unsigned_zero unsigned_one xor_zero_one xor_one_one)
    next
      case False
      have no_carry_test:
          "\<not> unsigned x + (max_unsigned - unsigned y) + 1 < modulus"
        using False by (simp add: max_unsigned_def; linarith)
      show ?thesis using b_zero False no_carry_test
        by (simp add: sub_borrow_def add_carry_def unsigned_not
            unsigned_zero unsigned_one xor_zero_one xor_one_one)
    qed
  next
    assume b_one: "b = one"
    show ?thesis
    proof (cases "unsigned x - unsigned y - 1 < 0")
      case True
      have carry_test:
          "unsigned x + (max_unsigned - unsigned y) < modulus"
        using True by (simp add: max_unsigned_def; linarith)
      show ?thesis using b_one True carry_test
        by (simp add: sub_borrow_def add_carry_def unsigned_not
            unsigned_zero unsigned_one xor_zero_one xor_one_one)
    next
      case False
      have no_carry_test:
          "\<not> unsigned x + (max_unsigned - unsigned y) < modulus"
        using False by (simp add: max_unsigned_def; linarith)
      show ?thesis using b_one False no_carry_test
        by (simp add: sub_borrow_def add_carry_def unsigned_not
            unsigned_zero unsigned_one xor_zero_one xor_one_one)
    qed
  qed
qed

lemma Z_add_is_or:
  assumes "0 \<le> i"
    and exclusive:
      "\<And>j. 0 \<le> j \<Longrightarrow> j \<le> i \<Longrightarrow>
        \<not> (Ztestbit x j \<and> Ztestbit y j)"
  shows "Ztestbit (x+y) i = (Ztestbit x i \<or> Ztestbit y i)"
  by (rule Zbits.Z_add_is_or[OF assms])

lemma add_is_or:
  assumes disjoint: "and x y = zero"
  shows "add x y = or x y"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have exclusive:
      "\<And>j. 0 \<le> j \<Longrightarrow> j \<le> i \<Longrightarrow>
        \<not> (Ztestbit (unsigned x) j \<and> Ztestbit (unsigned y) j)"
  proof -
    fix j
    assume j_nonnegative: "0 \<le> j" and j_le: "j \<le> i"
    have j_below: "j < zwordsize" using j_le range by linarith
    have and_bit: "testbit (and x y) j = testbit zero j"
      using disjoint by simp
    show "\<not> (Ztestbit (unsigned x) j \<and> Ztestbit (unsigned y) j)"
      using and_bit bits_and[OF j_nonnegative j_below]
        bits_zero[of j] by (simp add: testbit_def)
  qed
  have sum_bit:
      "Ztestbit (unsigned x + unsigned y) i =
       (Ztestbit (unsigned x) i \<or> Ztestbit (unsigned y) i)"
    by (rule Z_add_is_or[OF range(1) exclusive])
  have lhs:
      "testbit (add x y) i = Ztestbit (unsigned x + unsigned y) i"
    unfolding add_def by (rule testbit_repr[OF range])
  have rhs:
      "testbit (or x y) i = (testbit x i \<or> testbit y i)"
    by (rule bits_or[OF range])
  show "testbit (add x y) i = testbit (or x y) i"
    using lhs rhs sum_bit by (simp add: testbit_def)
qed

lemma xor_is_or:
  assumes disjoint: "and x y = zero"
  shows "xor x y = or x y"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have and_bit: "testbit (and x y) i = testbit zero i"
    using disjoint by simp
  have exclusive: "\<not> (testbit x i \<and> testbit y i)"
    using and_bit bits_and[OF range] bits_zero[of i] by simp
  show "testbit (xor x y) i = testbit (or x y) i"
    using bits_xor[OF range, of x y] bits_or[OF range, of x y] exclusive
    by blast
qed

lemma add_is_xor:
  assumes "and x y = zero"
  shows "add x y = xor x y"
  using add_is_or[OF assms] xor_is_or[OF assms] by simp

lemma add_and:
  assumes "and y z = zero"
  shows "add (and x y) (and x z) = and x (or y z)"
proof -
  have nested_disjoint: "and (and x y) (and x z) = zero"
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have yz_bit: "testbit (and y z) i = testbit zero i"
      using assms by simp
    show "testbit (and (and x y) (and x z)) i = testbit zero i"
      using bits_and[OF range, of y z] bits_and[OF range, of x y]
        bits_and[OF range, of x z]
        bits_and[OF range, of "and x y" "and x z"]
        bits_zero[of i] yz_bit by blast
  qed
  have "add (and x y) (and x z) = or (and x y) (and x z)"
    by (rule add_is_or[OF nested_disjoint])
  also have "... = and x (or y z)" by (rule sym, rule and_or_distrib)
  finally show ?thesis .
qed

lemma bits_shl:
  assumes range: "0 \<le> i" "i < zwordsize"
  shows "testbit (shl x y) i =
    (if i < unsigned y then False else testbit x (i-unsigned y))"
proof (cases "i < unsigned y")
  case True
  have nat_less: "nat i < nat (unsigned y)"
    using range unsigned_range[of y] True by simp
  show ?thesis unfolding shl_def
    using testbit_repr[of i "push_bit (nat (unsigned y)) (unsigned x)"]
      range True nat_less
    by (simp add: testbit_def Ztestbit_def bit_push_bit_iff_int)
next
  case False
  have shift_nonnegative: "0 \<le> unsigned y" using unsigned_range[of y] by simp
  have nat_le: "nat (unsigned y) \<le> nat i"
    using range shift_nonnegative False by simp
  have nat_diff: "nat (i-unsigned y) = nat i - nat (unsigned y)"
    using range shift_nonnegative False by simp
  show ?thesis unfolding shl_def
    using testbit_repr[of i "push_bit (nat (unsigned y)) (unsigned x)"]
      range False nat_le nat_diff
    by (simp add: testbit_def Ztestbit_def bit_push_bit_iff_int)
qed

lemma bits_shru:
  assumes range: "0 \<le> i" "i < zwordsize"
  shows "testbit (shru x y) i =
    (if i + unsigned y < zwordsize then testbit x (i+unsigned y) else False)"
proof -
  have shift_nonnegative: "0 \<le> unsigned y" using unsigned_range[of y] by simp
  have nat_add: "nat (i+unsigned y) = nat i + nat (unsigned y)"
    using range shift_nonnegative by simp
  have raw:
      "Ztestbit (drop_bit (nat (unsigned y)) (unsigned x)) i =
       Ztestbit (unsigned x) (i+unsigned y)"
    using range shift_nonnegative nat_add
    by (simp add: Ztestbit_def bit_drop_bit_eq ac_simps)
  show ?thesis
  proof (cases "i + unsigned y < zwordsize")
    case True
    show ?thesis unfolding shru_def
      using testbit_repr[of i "drop_bit (nat (unsigned y)) (unsigned x)"]
        range raw True by (simp add: testbit_def)
  next
    case False
    have above: "zwordsize \<le> i + unsigned y" using False by simp
    have no_bit: "\<not> testbit x (i+unsigned y)" by (rule bits_above[OF above])
    show ?thesis unfolding shru_def
      using testbit_repr[of i "drop_bit (nat (unsigned y)) (unsigned x)"]
        range raw False no_bit by (simp add: testbit_def)
  qed
qed

lemma bits_shr:
  assumes range: "0 \<le> i" "i < zwordsize"
  shows "testbit (shr x y) i =
    testbit x (if i + unsigned y < zwordsize
      then i + unsigned y else zwordsize-1)"
proof -
  have shift_nonnegative: "0 \<le> unsigned y" using unsigned_range[of y] by simp
  have nat_add: "nat (i+unsigned y) = nat i + nat (unsigned y)"
    using range shift_nonnegative by simp
  have raw:
      "Ztestbit (drop_bit (nat (unsigned y)) (signed x)) i =
       Ztestbit (signed x) (i+unsigned y)"
    using range shift_nonnegative nat_add
    by (simp add: Ztestbit_def bit_drop_bit_eq ac_simps)
  show ?thesis unfolding shr_def
    using testbit_repr[of i "drop_bit (nat (unsigned y)) (signed x)"]
      bits_signed[of "i+unsigned y" x] range shift_nonnegative raw
    by simp
qed

lemma shl_zero: "shl x zero = x"
  by (rule same_bits_eq; simp add: bits_shl unsigned_zero)

lemma bitwise_binop_shl:
  assumes bit_spec:
      "\<And>x y i. 0 \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
        testbit (f x y) i = f' (testbit x i) (testbit y i)"
    and zero: "f' False False = False"
  shows "f (shl x n) (shl y n) = shl (f x y) n"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have shift_nonnegative: "0 \<le> unsigned n" using unsigned_range[of n] by simp
  have lhs:
      "testbit (f (shl x n) (shl y n)) i =
       f' (testbit (shl x n) i) (testbit (shl y n) i)"
    by (rule bit_spec[OF range])
  show "testbit (f (shl x n) (shl y n)) i = testbit (shl (f x y) n) i"
  proof (cases "i < unsigned n")
    case True
    show ?thesis using lhs bits_shl[OF range] True zero by simp
  next
    case False
    have shifted_range: "0 \<le> i-unsigned n" "i-unsigned n < zwordsize"
      using range shift_nonnegative False by linarith+
    have inner: "testbit (f x y) (i-unsigned n) =
        f' (testbit x (i-unsigned n)) (testbit y (i-unsigned n))"
      by (rule bit_spec[OF shifted_range])
    show ?thesis using lhs bits_shl[OF range] False inner by simp
  qed
qed

lemma bool_and_false: "(False \<and> False) = False"
  by (rule iffI; blast)

lemma bool_or_false: "(False \<or> False) = False"
  by (rule iffI; blast)

lemma bool_xor_false: "(False \<noteq> False) = False"
  by (rule iffI; blast)

lemma and_shl: "and (shl x n) (shl y n) = shl (and x y) n"
  by (rule bitwise_binop_shl[where f="and" and f'="(\<and>)",
        OF bits_and bool_and_false])

lemma or_shl: "or (shl x n) (shl y n) = shl (or x y) n"
  by (rule bitwise_binop_shl[where f="or" and f'="(\<or>)",
        OF bits_or bool_or_false])

lemma lt_zero_iff_sign_bit:
  "lt x zero \<longleftrightarrow> testbit x (zwordsize-1)"
proof (cases "unsigned x < half_modulus")
  case True
  have nonnegative: "0 \<le> unsigned x" using unsigned_range[of x] by simp
  have signed_value: "signed x = unsigned x"
    using True by (simp add: signed_def)
  have not_negative: "\<not> lt x zero"
    using signed_value nonnegative by (simp add: lt_def signed_zero)
  have no_sign_bit: "\<not> testbit x (zwordsize-1)"
    using sign_bit_of_unsigned[of x] True by simp
  show ?thesis using not_negative no_sign_bit by simp
next
  case False
  have below: "unsigned x < modulus" using unsigned_range[of x] by simp
  have signed_value: "signed x = unsigned x - modulus"
    using False by (simp add: signed_def)
  have negative: "lt x zero"
    using signed_value below by (simp add: lt_def signed_zero)
  have sign_bit: "testbit x (zwordsize-1)"
    using sign_bit_of_unsigned[of x] False by simp
  show ?thesis using negative sign_bit by simp
qed

lemma xor_shl: "xor (shl x n) (shl y n) = shl (xor x y) n"
  by (rule bitwise_binop_shl[where f="xor" and f'="(\<noteq>)",
        OF bits_xor bool_xor_false])

lemma ltu_inv:
  assumes "ltu x y"
  shows "0 \<le> unsigned x \<and> unsigned x < unsigned y"
  using assms unsigned_range[of x] by (simp add: ltu_def)

lemma ltu_iwordsize_inv:
  assumes "ltu x iwordsize"
  shows "0 \<le> unsigned x \<and> unsigned x < zwordsize"
  using ltu_inv[OF assms] unsigned_repr_wordsize by simp

lemma unsigned_add_small:
  assumes "unsigned y < zwordsize" "unsigned z < zwordsize"
  shows "unsigned (add y z) = unsigned y + unsigned z"
proof -
  have nonnegative: "0 \<le> unsigned y + unsigned z"
    using unsigned_range[of y] unsigned_range[of z] by linarith
  have upper: "unsigned y + unsigned z \<le> max_unsigned"
    using assms two_wordsize_max_unsigned by linarith
  show ?thesis unfolding add_def by (rule unsigned_repr[OF nonnegative upper])
qed

lemma unsigned_sub_small:
  assumes "unsigned b \<le> unsigned a" "unsigned a < zwordsize"
  shows "unsigned (sub a b) = unsigned a - unsigned b"
proof -
  have nonnegative: "0 \<le> unsigned a - unsigned b" using assms by linarith
  have upper: "unsigned a - unsigned b \<le> max_unsigned"
    using assms wordsize_max_unsigned unsigned_range[of b] by linarith
  show ?thesis unfolding sub_def by (rule unsigned_repr[OF nonnegative upper])
qed

lemma shl_shl:
  assumes "ltu y iwordsize" "ltu z iwordsize" "ltu (add y z) iwordsize"
  shows "shl (shl x y) z = shl x (add y z)"
proof -
  have y_range: "0 \<le> unsigned y" "unsigned y < zwordsize"
    using ltu_iwordsize_inv[OF assms(1)] by auto
  have z_range: "0 \<le> unsigned z" "unsigned z < zwordsize"
    using ltu_iwordsize_inv[OF assms(2)] by auto
  have sum_value: "unsigned (add y z) = unsigned y + unsigned z"
    by (rule unsigned_add_small[OF y_range(2) z_range(2)])
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    show "testbit (shl (shl x y) z) i = testbit (shl x (add y z)) i"
    proof (cases "i < unsigned z")
      case True
      then show ?thesis
        using bits_shl[OF range, of "shl x y" z]
          bits_shl[OF range, of x "add y z"] sum_value y_range z_range
        by simp
    next
      case False
      have shifted_range: "0 \<le> i - unsigned z" "i - unsigned z < zwordsize"
        using range z_range False by linarith+
      have outer:
          "testbit (shl (shl x y) z) i = testbit (shl x y) (i-unsigned z)"
        using bits_shl[OF range, of "shl x y" z] False by simp
      have inner:
          "testbit (shl x y) (i-unsigned z) =
           (if i-unsigned z < unsigned y then False
            else testbit x (i-unsigned z-unsigned y))"
        by (rule bits_shl[OF shifted_range])
      have target:
          "testbit (shl x (add y z)) i =
           (if i < unsigned y + unsigned z then False
            else testbit x (i-(unsigned y+unsigned z)))"
        using bits_shl[OF range, of x "add y z"] sum_value by simp
      show ?thesis
      proof (cases "i-unsigned z < unsigned y")
        case True
        have "i < unsigned y + unsigned z" using True by linarith
        then show ?thesis using outer inner target True by simp
      next
        case False
        have not_below: "\<not> i < unsigned y + unsigned z"
          using False by linarith
        have index_equal:
            "i - unsigned z - unsigned y = i - (unsigned y + unsigned z)"
          by linarith
        show ?thesis using outer inner target False not_below index_equal by simp
      qed
    qed
  qed
qed

lemma sub_ltu:
  assumes "ltu x y"
  shows "0 \<le> unsigned y - unsigned x \<and>
    unsigned y - unsigned x \<le> unsigned y"
  using ltu_inv[OF assms] unsigned_range[of x] by linarith

lemma shru_zero: "shru x zero = x"
  by (rule same_bits_eq; simp add: bits_shru unsigned_zero)

lemma bitwise_binop_shru:
  assumes bit_spec:
      "\<And>x y i. 0 \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
        testbit (f x y) i = f' (testbit x i) (testbit y i)"
    and zero: "f' False False = False"
  shows "f (shru x n) (shru y n) = shru (f x y) n"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have shift_nonnegative: "0 \<le> unsigned n" using unsigned_range[of n] by simp
  have lhs:
      "testbit (f (shru x n) (shru y n)) i =
       f' (testbit (shru x n) i) (testbit (shru y n) i)"
    by (rule bit_spec[OF range])
  show "testbit (f (shru x n) (shru y n)) i = testbit (shru (f x y) n) i"
  proof (cases "i + unsigned n < zwordsize")
    case True
    have shifted_range: "0 \<le> i+unsigned n" "i+unsigned n < zwordsize"
      using range shift_nonnegative True by linarith+
    have inner: "testbit (f x y) (i+unsigned n) =
        f' (testbit x (i+unsigned n)) (testbit y (i+unsigned n))"
      by (rule bit_spec[OF shifted_range])
    show ?thesis using lhs bits_shru[OF range] True inner by simp
  next
    case False
    show ?thesis using lhs bits_shru[OF range] False zero by simp
  qed
qed

lemma and_shru: "and (shru x n) (shru y n) = shru (and x y) n"
  by (rule bitwise_binop_shru[where f="and" and f'="(\<and>)",
        OF bits_and bool_and_false])

lemma or_shru: "or (shru x n) (shru y n) = shru (or x y) n"
  by (rule bitwise_binop_shru[where f="or" and f'="(\<or>)",
        OF bits_or bool_or_false])

lemma xor_shru: "xor (shru x n) (shru y n) = shru (xor x y) n"
  by (rule bitwise_binop_shru[where f="xor" and f'="(\<noteq>)",
        OF bits_xor bool_xor_false])

lemma shru_shru:
  assumes "ltu y iwordsize" "ltu z iwordsize" "ltu (add y z) iwordsize"
  shows "shru (shru x y) z = shru x (add y z)"
proof -
  have y_range: "0 \<le> unsigned y" "unsigned y < zwordsize"
    using ltu_iwordsize_inv[OF assms(1)] by auto
  have z_range: "0 \<le> unsigned z" "unsigned z < zwordsize"
    using ltu_iwordsize_inv[OF assms(2)] by auto
  have sum_value: "unsigned (add y z) = unsigned y + unsigned z"
    by (rule unsigned_add_small[OF y_range(2) z_range(2)])
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have target:
        "testbit (shru x (add y z)) i =
         (if i + (unsigned y + unsigned z) < zwordsize
          then testbit x (i + (unsigned y + unsigned z)) else False)"
      using bits_shru[OF range, of x "add y z"] sum_value by simp
    show "testbit (shru (shru x y) z) i = testbit (shru x (add y z)) i"
    proof (cases "i + unsigned z < zwordsize")
      case True
      have shifted_range:
          "0 \<le> i + unsigned z" "i + unsigned z < zwordsize"
        using range z_range True by linarith+
      have outer:
          "testbit (shru (shru x y) z) i = testbit (shru x y) (i+unsigned z)"
        using bits_shru[OF range, of "shru x y" z] True by simp
      have inner:
          "testbit (shru x y) (i+unsigned z) =
           (if i+unsigned z+unsigned y < zwordsize
            then testbit x (i+unsigned z+unsigned y) else False)"
        by (rule bits_shru[OF shifted_range])
      have index_equal:
          "i + unsigned z + unsigned y = i + (unsigned y + unsigned z)"
        by linarith
      have inner':
          "testbit (shru x y) (i+unsigned z) =
           (if i + (unsigned y + unsigned z) < zwordsize
            then testbit x (i + (unsigned y + unsigned z)) else False)"
        using inner unfolding index_equal .
      show ?thesis using outer inner' target by simp
    next
      case False
      have outer: "\<not> testbit (shru (shru x y) z) i"
        using bits_shru[OF range, of "shru x y" z] False by simp
      have target_false: "\<not> i + (unsigned y + unsigned z) < zwordsize"
        using False y_range by linarith
      show ?thesis using outer target target_false by simp
    qed
  qed
qed

lemma shr_zero: "shr x zero = x"
  by (rule same_bits_eq; simp add: bits_shr unsigned_zero)

lemma bitwise_binop_shr:
  assumes bit_spec:
      "\<And>x y i. 0 \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
        testbit (f x y) i = f' (testbit x i) (testbit y i)"
  shows "f (shr x n) (shr y n) = shr (f x y) n"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  let ?j = "if i + unsigned n < zwordsize then i + unsigned n else zwordsize-1"
  have shift_nonnegative: "0 \<le> unsigned n" using unsigned_range[of n] by simp
  have selected_range: "0 \<le> ?j \<and> ?j < zwordsize"
  proof (cases "i + unsigned n < zwordsize")
    case True
    have selected: "?j = i + unsigned n" using True by simp
    show ?thesis using selected range shift_nonnegative True by linarith
  next
    case False
    have zwordsize_positive: "0 < zwordsize"
      using wordsize_pos by (simp add: zwordsize_def)
    have selected: "?j = zwordsize - 1" using False by simp
    show ?thesis using selected zwordsize_positive by linarith
  qed
  have selected_nonnegative: "0 \<le> ?j" using selected_range by simp
  have selected_below: "?j < zwordsize" using selected_range by simp
  have lhs:
      "testbit (f (shr x n) (shr y n)) i =
       f' (testbit (shr x n) i) (testbit (shr y n) i)"
    by (rule bit_spec[OF range])
  have inner: "testbit (f x y) ?j = f' (testbit x ?j) (testbit y ?j)"
    by (rule bit_spec[OF selected_nonnegative selected_below])
  show "testbit (f (shr x n) (shr y n)) i = testbit (shr (f x y) n) i"
    using lhs inner bits_shr[OF range] by simp
qed

lemma unsigned_iwordsize_sub:
  assumes "ltu n iwordsize"
  shows "unsigned (sub iwordsize n) = zwordsize - unsigned n"
proof -
  have shift_range: "0 \<le> unsigned n" "unsigned n < zwordsize"
    using ltu_iwordsize_inv[OF assms] by auto
  have difference_nonnegative: "0 \<le> zwordsize-unsigned n"
    using shift_range by linarith
  have difference_upper: "zwordsize-unsigned n \<le> max_unsigned"
    using wordsize_max_unsigned shift_range by linarith
  show ?thesis unfolding sub_def using unsigned_repr_wordsize
    unsigned_repr[OF difference_nonnegative difference_upper] by simp
qed

lemma and_shr: "and (shr x n) (shr y n) = shr (and x y) n"
  by (rule bitwise_binop_shr[where f="and" and f'="(\<and>)", OF bits_and])

lemma or_shr: "or (shr x n) (shr y n) = shr (or x y) n"
  by (rule bitwise_binop_shr[where f="or" and f'="(\<or>)", OF bits_or])

lemma rotation_sum_amount:
  assumes "zwordsize dvd modulus"
  shows "unsigned (modu (add n m) iwordsize) =
    (unsigned n + unsigned m) mod zwordsize"
proof -
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  have add_value:
      "unsigned (add n m) = (unsigned n + unsigned m) mod modulus"
    by (simp add: add_def unsigned_repr_eq)
  let ?q = "unsigned (add n m) mod zwordsize"
  have q_range: "0 \<le> ?q" "?q < zwordsize" using width_positive by simp_all
  have q_upper: "?q \<le> max_unsigned"
    using q_range wordsize_max_unsigned by linarith
  have normalized: "unsigned (repr ?q) = ?q"
    by (rule unsigned_repr[OF q_range(1) q_upper])
  have divisor: "unsigned iwordsize = zwordsize"
    by (rule unsigned_repr_wordsize)
  have modu_value: "unsigned (modu (add n m) iwordsize) = ?q"
    unfolding modu_def using normalized divisor by simp
  have nested_mod:
      "(unsigned n + unsigned m) mod modulus mod zwordsize =
       (unsigned n + unsigned m) mod zwordsize"
    by (rule mod_mod_cancel[OF assms])
  show ?thesis using modu_value add_value nested_mod by simp
qed

lemma xor_shr: "xor (shr x n) (shr y n) = shr (xor x y) n"
  by (rule bitwise_binop_shr[where f="xor" and f'="(\<noteq>)", OF bits_xor])

lemma shr_shr:
  assumes "ltu y iwordsize" "ltu z iwordsize" "ltu (add y z) iwordsize"
  shows "shr (shr x y) z = shr x (add y z)"
proof -
  have y_range: "0 \<le> unsigned y" "unsigned y < zwordsize"
    using ltu_iwordsize_inv[OF assms(1)] by auto
  have z_range: "0 \<le> unsigned z" "unsigned z < zwordsize"
    using ltu_iwordsize_inv[OF assms(2)] by auto
  have sum_value: "unsigned (add y z) = unsigned y + unsigned z"
    by (rule unsigned_add_small[OF y_range(2) z_range(2)])
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    let ?j = "if i + unsigned z < zwordsize
      then i + unsigned z else zwordsize-1"
    have j_range: "0 \<le> ?j" "?j < zwordsize"
      using range z_range wordsize_pos
      by (cases "i + unsigned z < zwordsize"; simp add: zwordsize_def; linarith)+
    have outer: "testbit (shr (shr x y) z) i = testbit (shr x y) ?j"
      by (rule bits_shr[OF range])
    have inner:
        "testbit (shr x y) ?j =
         testbit x (if ?j + unsigned y < zwordsize
           then ?j + unsigned y else zwordsize-1)"
      by (rule bits_shr[OF j_range])
    have target:
        "testbit (shr x (add y z)) i =
         testbit x (if i + (unsigned y + unsigned z) < zwordsize
           then i + (unsigned y + unsigned z) else zwordsize-1)"
      using bits_shr[OF range, of x "add y z"] sum_value by simp
    have selector:
        "(if ?j + unsigned y < zwordsize then ?j + unsigned y else zwordsize-1) =
         (if i + (unsigned y + unsigned z) < zwordsize
          then i + (unsigned y + unsigned z) else zwordsize-1)"
      using y_range z_range range
      by (cases "i + unsigned z < zwordsize";
          cases "?j + unsigned y < zwordsize"; simp; linarith)
    show "testbit (shr (shr x y) z) i = testbit (shr x (add y z)) i"
      using outer inner target selector by simp
  qed
qed

lemma and_shr_shru:
  "and (shr x z) (shru y z) = shru (and x y) z"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have shift_nonnegative: "0 \<le> unsigned z"
    using unsigned_range[of z] by simp
  have lhs:
      "testbit (and (shr x z) (shru y z)) i =
       (testbit (shr x z) i \<and> testbit (shru y z) i)"
    by (rule bits_and[OF range])
  have shr_bit:
      "testbit (shr x z) i =
       testbit x (if i+unsigned z < zwordsize
         then i+unsigned z else zwordsize-1)"
    by (rule bits_shr[OF range])
  have shru_bit:
      "testbit (shru y z) i =
       (if i+unsigned z < zwordsize then testbit y (i+unsigned z) else False)"
    by (rule bits_shru[OF range])
  have target:
      "testbit (shru (and x y) z) i =
       (if i+unsigned z < zwordsize
        then testbit (and x y) (i+unsigned z) else False)"
    by (rule bits_shru[OF range])
  show "testbit (and (shr x z) (shru y z)) i = testbit (shru (and x y) z) i"
  proof (cases "i+unsigned z < zwordsize")
    case True
    have source_range: "0 \<le> i+unsigned z" "i+unsigned z < zwordsize"
      using range shift_nonnegative True by linarith+
    have source_and:
        "testbit (and x y) (i+unsigned z) =
         (testbit x (i+unsigned z) \<and> testbit y (i+unsigned z))"
      by (rule bits_and[OF source_range])
    show ?thesis using lhs shr_bit shru_bit target source_and True by simp
  next
    case False
    show ?thesis using lhs shr_bit shru_bit target False by simp
  qed
qed

lemma shr_and_shru_and:
  assumes "shru (shl z y) y = z"
  shows "and (shr x y) z = and (shru x y) z"
proof -
  have "and (shr x y) z = and (shr x y) (shru (shl z y) y)"
    using assms by simp
  also have "... = shru (and x (shl z y)) y"
    by (rule and_shr_shru)
  also have "... = and (shru x y) (shru (shl z y) y)"
    by (rule sym, rule and_shru)
  also have "... = and (shru x y) z" using assms by simp
  finally show ?thesis .
qed

lemma shru_lt_zero:
  "shru x (repr (zwordsize-1)) = (if lt x zero then one else zero)"
proof -
  have shift_nonnegative: "0 \<le> zwordsize-1"
    using wordsize_pos by (simp add: zwordsize_def)
  have shift_upper: "zwordsize-1 \<le> max_unsigned"
    using wordsize_max_unsigned by linarith
  have shift_value: "unsigned (repr (zwordsize-1)) = zwordsize-1"
    by (rule unsigned_repr[OF shift_nonnegative shift_upper])
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have source:
        "testbit (shru x (repr (zwordsize-1))) i =
         (if i+(zwordsize-1) < zwordsize
          then testbit x (i+(zwordsize-1)) else False)"
      using bits_shru[OF range, of x "repr (zwordsize-1)"] shift_value by simp
    have condition: "i+(zwordsize-1) < zwordsize \<longleftrightarrow> i=0"
      using range by linarith
    show "testbit (shru x (repr (zwordsize-1))) i =
        testbit (if lt x zero then one else zero) i"
      using source condition lt_zero_iff_sign_bit[of x]
        bits_one[OF range] bits_zero[of i]
      by (cases "lt x zero"; cases "i=0"; simp)
  qed
qed

lemma shr_lt_zero:
  "shr x (repr (zwordsize-1)) = (if lt x zero then mone else zero)"
proof -
  have shift_nonnegative: "0 \<le> zwordsize-1"
    using wordsize_pos by (simp add: zwordsize_def)
  have shift_upper: "zwordsize-1 \<le> max_unsigned"
    using wordsize_max_unsigned by linarith
  have shift_value: "unsigned (repr (zwordsize-1)) = zwordsize-1"
    by (rule unsigned_repr[OF shift_nonnegative shift_upper])
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have selector:
        "(if i+(zwordsize-1) < zwordsize
          then i+(zwordsize-1) else zwordsize-1) = zwordsize-1"
      using range by (cases "i+(zwordsize-1) < zwordsize"; simp; linarith)
    have source_raw:
        "testbit (shr x (repr (zwordsize-1))) i =
         testbit x (if i+unsigned (repr (zwordsize-1)) < zwordsize
           then i+unsigned (repr (zwordsize-1)) else zwordsize-1)"
      by (rule bits_shr[OF range])
    have source_shifted:
        "testbit (shr x (repr (zwordsize-1))) i =
         testbit x (if i+(zwordsize-1) < zwordsize
           then i+(zwordsize-1) else zwordsize-1)"
      using source_raw shift_value by simp
    have source:
        "testbit (shr x (repr (zwordsize-1))) i = testbit x (zwordsize-1)"
      using source_shifted unfolding selector .
    show "testbit (shr x (repr (zwordsize-1))) i =
        testbit (if lt x zero then mone else zero) i"
      using source lt_zero_iff_sign_bit[of x]
        bits_mone[OF range] bits_zero[of i]
      by (cases "lt x zero"; simp)
  qed
qed

unbundle bit_operations_syntax

lemma bits_rol:
  assumes range: "0 \<le> i" "i < zwordsize"
  shows "testbit (rol x y) i =
    testbit x ((i - unsigned y) mod zwordsize)"
proof -
  let ?j = "unsigned y mod zwordsize"
  let ?left = "push_bit (nat ?j) (unsigned x)"
  let ?right = "drop_bit (nat (zwordsize-?j)) (unsigned x)"
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  have j_nonnegative: "0 \<le> ?j" using width_positive by simp
  have j_below: "?j < zwordsize" using width_positive by simp
  have right_shift_nonnegative: "0 \<le> zwordsize-?j"
    using j_below by linarith
  have decomposition:
      "testbit (rol x y) i = (Ztestbit ?left i \<or> Ztestbit ?right i)"
  proof -
    have represented:
        "testbit (repr (?left OR ?right)) i = Ztestbit (?left OR ?right) i"
      by (rule testbit_repr[OF range])
    have raw_or:
        "Ztestbit (?left OR ?right) i =
         (Ztestbit ?left i \<or> Ztestbit ?right i)"
      using range(1) by (simp add: Ztestbit_def bit_or_int_iff)
    show ?thesis unfolding rol_def Let_def
      using represented raw_or by simp
  qed
  have left_bit:
      "Ztestbit ?left i = (if i < ?j then False else Ztestbit (unsigned x) (i-?j))"
    by (rule Zbits.Ztestbit_push_bit[OF range(1) j_nonnegative])
  have right_bit:
      "Ztestbit ?right i = Ztestbit (unsigned x) (i+(zwordsize-?j))"
    by (rule Zbits.Ztestbit_drop_bit[OF range(1) right_shift_nonnegative])
  have reduced_shift:
      "(i-unsigned y) mod zwordsize = (i-?j) mod zwordsize"
    by (simp add: mod_simps)
  show ?thesis
  proof (cases "i < ?j")
    case True
    have wrapped_range:
        "0 \<le> i + zwordsize - ?j" "i + zwordsize - ?j < zwordsize"
      using range j_nonnegative j_below True by linarith+
    have wrapped:
        "(i-?j) mod zwordsize = i + zwordsize - ?j"
      by (rule int_mod_pos_eq[of "i-?j" zwordsize "-1"
          "i+zwordsize-?j"])
        (use width_positive wrapped_range in linarith)+
    have target_index:
        "(i-unsigned y) mod zwordsize = i + zwordsize - ?j"
    proof -
      have "(i-unsigned y) mod zwordsize = (i-?j) mod zwordsize"
        by (rule reduced_shift)
      also have "... = i + zwordsize - ?j" by (rule wrapped)
      finally show ?thesis .
    qed
    have no_left: "\<not> Ztestbit ?left i" using left_bit True by simp
    have rol_right: "testbit (rol x y) i = Ztestbit ?right i"
      using decomposition no_left by simp
    have target_bits:
        "Ztestbit (unsigned x) (i+zwordsize-?j) =
         Ztestbit (unsigned x) ((i-unsigned y) mod zwordsize)"
      by (rule sym, rule arg_cong[OF target_index])
    have "testbit (rol x y) i = Ztestbit ?right i" by (rule rol_right)
    also have "... = Ztestbit (unsigned x) (i+zwordsize-?j)"
      using right_bit by (simp add: algebra_simps)
    also have "... = Ztestbit (unsigned x) ((i-unsigned y) mod zwordsize)"
      by (rule target_bits)
    also have "... = testbit x ((i-unsigned y) mod zwordsize)"
      by (simp add: testbit_def)
    finally show ?thesis .
  next
    case False
    have direct_range: "0 \<le> i-?j" "i-?j < zwordsize"
      using range j_nonnegative False by linarith+
    have direct: "(i-?j) mod zwordsize = i-?j"
      by (rule mod_pos_pos_trivial[OF direct_range(1)])
        (use direct_range width_positive in linarith)
    have above: "zwordsize \<le> i+(zwordsize-?j)"
      using False by linarith
    have no_right: "\<not> Ztestbit (unsigned x) (i+(zwordsize-?j))"
      using bits_above[OF above, of x] by (simp add: testbit_def)
    have target_index: "(i-unsigned y) mod zwordsize = i-?j"
    proof -
      have "(i-unsigned y) mod zwordsize = (i-?j) mod zwordsize"
        by (rule reduced_shift)
      also have "... = i-?j" by (rule direct)
      finally show ?thesis .
    qed
    have no_right_raw: "\<not> Ztestbit ?right i" using right_bit no_right by simp
    have rol_left: "testbit (rol x y) i = Ztestbit ?left i"
      using decomposition no_right_raw by simp
    have left_source: "Ztestbit ?left i = Ztestbit (unsigned x) (i-?j)"
      using left_bit False by simp
    have target_bits:
        "Ztestbit (unsigned x) (i-?j) =
         Ztestbit (unsigned x) ((i-unsigned y) mod zwordsize)"
      by (rule sym, rule arg_cong[OF target_index])
    have "testbit (rol x y) i = Ztestbit ?left i" by (rule rol_left)
    also have "... = Ztestbit (unsigned x) (i-?j)" by (rule left_source)
    also have "... = Ztestbit (unsigned x) ((i-unsigned y) mod zwordsize)"
      by (rule target_bits)
    also have "... = testbit x ((i-unsigned y) mod zwordsize)"
      by (simp add: testbit_def)
    finally show ?thesis .
  qed
qed

lemma bits_ror:
  assumes range: "0 \<le> i" "i < zwordsize"
  shows "testbit (ror x y) i =
    testbit x ((i + unsigned y) mod zwordsize)"
proof -
  let ?j = "unsigned y mod zwordsize"
  let ?left = "drop_bit (nat ?j) (unsigned x)"
  let ?right = "push_bit (nat (zwordsize-?j)) (unsigned x)"
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  have j_nonnegative: "0 \<le> ?j" using width_positive by simp
  have j_below: "?j < zwordsize" using width_positive by simp
  have right_shift_nonnegative: "0 \<le> zwordsize-?j"
    using j_below by linarith
  have decomposition:
      "testbit (ror x y) i = (Ztestbit ?left i \<or> Ztestbit ?right i)"
  proof -
    have represented:
        "testbit (repr (?left OR ?right)) i = Ztestbit (?left OR ?right) i"
      by (rule testbit_repr[OF range])
    have raw_or:
        "Ztestbit (?left OR ?right) i =
         (Ztestbit ?left i \<or> Ztestbit ?right i)"
      using range(1) by (simp add: Ztestbit_def bit_or_int_iff)
    show ?thesis unfolding ror_def Let_def using represented raw_or by simp
  qed
  have left_bit:
      "Ztestbit ?left i = Ztestbit (unsigned x) (i+?j)"
    by (rule Zbits.Ztestbit_drop_bit[OF range(1) j_nonnegative])
  have right_bit:
      "Ztestbit ?right i =
       (if i < zwordsize-?j then False
        else Ztestbit (unsigned x) (i-(zwordsize-?j)))"
    by (rule Zbits.Ztestbit_push_bit[OF range(1) right_shift_nonnegative])
  have reduced_shift:
      "(i+unsigned y) mod zwordsize = (i+?j) mod zwordsize"
    by (simp add: mod_simps)
  show ?thesis
  proof (cases "i+?j < zwordsize")
    case True
    have direct_range: "0 \<le> i+?j" "i+?j < zwordsize"
      using range j_nonnegative True by linarith+
    have direct: "(i+?j) mod zwordsize = i+?j"
      by (rule mod_pos_pos_trivial[OF direct_range(1)])
        (use direct_range width_positive in linarith)
    have target_index: "(i+unsigned y) mod zwordsize = i+?j"
    proof -
      have "(i+unsigned y) mod zwordsize = (i+?j) mod zwordsize"
        by (rule reduced_shift)
      also have "... = i+?j" by (rule direct)
      finally show ?thesis .
    qed
    have right_false: "i < zwordsize-?j" using True by linarith
    have no_right: "\<not> Ztestbit ?right i" using right_bit right_false by simp
    have ror_left: "testbit (ror x y) i = Ztestbit ?left i"
      using decomposition no_right by simp
    have target_bits:
        "Ztestbit (unsigned x) (i+?j) =
         Ztestbit (unsigned x) ((i+unsigned y) mod zwordsize)"
      by (rule sym, rule arg_cong[OF target_index])
    have "testbit (ror x y) i = Ztestbit ?left i" by (rule ror_left)
    also have "... = Ztestbit (unsigned x) (i+?j)" by (rule left_bit)
    also have "... = Ztestbit (unsigned x) ((i+unsigned y) mod zwordsize)"
      by (rule target_bits)
    also have "... = testbit x ((i+unsigned y) mod zwordsize)"
      by (simp add: testbit_def)
    finally show ?thesis .
  next
    case False
    have wrapped_range:
        "0 \<le> i+?j-zwordsize" "i+?j-zwordsize < zwordsize"
      using range j_nonnegative j_below False by linarith+
    have wrapped: "(i+?j) mod zwordsize = i+?j-zwordsize"
      by (rule int_mod_pos_eq[of "i+?j" zwordsize 1 "i+?j-zwordsize"])
        (use width_positive wrapped_range in linarith)+
    have target_index:
        "(i+unsigned y) mod zwordsize = i+?j-zwordsize"
    proof -
      have "(i+unsigned y) mod zwordsize = (i+?j) mod zwordsize"
        by (rule reduced_shift)
      also have "... = i+?j-zwordsize" by (rule wrapped)
      finally show ?thesis .
    qed
    have no_left_source: "zwordsize \<le> i+?j" using False by simp
    have no_left: "\<not> Ztestbit (unsigned x) (i+?j)"
      using bits_above[OF no_left_source, of x] by (simp add: testbit_def)
    have no_left_raw: "\<not> Ztestbit ?left i" using left_bit no_left by simp
    have right_active: "\<not> i < zwordsize-?j" using False by linarith
    have right_source:
        "Ztestbit ?right i = Ztestbit (unsigned x) (i+?j-zwordsize)"
      using right_bit right_active by (simp add: algebra_simps)
    have ror_right: "testbit (ror x y) i = Ztestbit ?right i"
      using decomposition no_left_raw by simp
    have target_bits:
        "Ztestbit (unsigned x) (i+?j-zwordsize) =
         Ztestbit (unsigned x) ((i+unsigned y) mod zwordsize)"
      by (rule sym, rule arg_cong[OF target_index])
    have "testbit (ror x y) i = Ztestbit ?right i" by (rule ror_right)
    also have "... = Ztestbit (unsigned x) (i+?j-zwordsize)"
      by (rule right_source)
    also have "... = Ztestbit (unsigned x) ((i+unsigned y) mod zwordsize)"
      by (rule target_bits)
    also have "... = testbit x ((i+unsigned y) mod zwordsize)"
      by (simp add: testbit_def)
    finally show ?thesis .
  qed
qed

unbundle no bit_operations_syntax

lemma shl_rolm:
  assumes "ltu n iwordsize"
  shows "shl x n = rolm x n (shl mone n)"
proof -
  have shift_range: "0 \<le> unsigned n" "unsigned n < zwordsize"
    using ltu_iwordsize_inv[OF assms] by auto
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have left:
        "testbit (shl x n) i =
         (if i < unsigned n then False else testbit x (i-unsigned n))"
      by (rule bits_shl[OF range])
    have right:
        "testbit (rolm x n (shl mone n)) i =
         (testbit (rol x n) i \<and> testbit (shl mone n) i)"
      unfolding rolm_def by (rule bits_and[OF range])
    have rotated:
        "testbit (rol x n) i = testbit x ((i-unsigned n) mod zwordsize)"
      by (rule bits_rol[OF range])
    have mask:
        "testbit (shl mone n) i =
         (if i < unsigned n then False else testbit mone (i-unsigned n))"
      by (rule bits_shl[OF range])
    show "testbit (shl x n) i = testbit (rolm x n (shl mone n)) i"
    proof (cases "i < unsigned n")
      case True
      then show ?thesis using left right mask by simp
    next
      case False
      have source_range: "0 \<le> i-unsigned n" "i-unsigned n < zwordsize"
        using range shift_range False by linarith+
      have direct: "(i-unsigned n) mod zwordsize = i-unsigned n"
        by (rule mod_pos_pos_trivial[OF source_range(1)])
          (use source_range width_positive in linarith)
      have mask_true: "testbit mone (i-unsigned n)"
        by (rule bits_mone[OF source_range])
      show ?thesis using left right rotated mask False direct mask_true by simp
    qed
  qed
qed

lemma shru_rolm:
  assumes "ltu n iwordsize"
  shows "shru x n = rolm x (sub iwordsize n) (shru mone n)"
proof -
  have shift_range: "0 \<le> unsigned n" "unsigned n < zwordsize"
    using ltu_iwordsize_inv[OF assms] by auto
  have amount: "unsigned (sub iwordsize n) = zwordsize-unsigned n"
    by (rule unsigned_iwordsize_sub[OF assms])
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have left:
        "testbit (shru x n) i =
         (if i+unsigned n < zwordsize then testbit x (i+unsigned n) else False)"
      by (rule bits_shru[OF range])
    have right:
        "testbit (rolm x (sub iwordsize n) (shru mone n)) i =
         (testbit (rol x (sub iwordsize n)) i \<and> testbit (shru mone n) i)"
      unfolding rolm_def by (rule bits_and[OF range])
    have rotated:
        "testbit (rol x (sub iwordsize n)) i =
         testbit x ((i-(zwordsize-unsigned n)) mod zwordsize)"
      using bits_rol[OF range, of x "sub iwordsize n"] amount by simp
    have mask:
        "testbit (shru mone n) i =
         (if i+unsigned n < zwordsize then testbit mone (i+unsigned n) else False)"
      by (rule bits_shru[OF range])
    show "testbit (shru x n) i =
        testbit (rolm x (sub iwordsize n) (shru mone n)) i"
    proof (cases "i+unsigned n < zwordsize")
      case True
      have source_range: "0 \<le> i+unsigned n" "i+unsigned n < zwordsize"
        using range shift_range True by linarith+
      have rotated_index:
          "(i-(zwordsize-unsigned n)) mod zwordsize = i+unsigned n"
        by (rule int_mod_pos_eq[of "i-(zwordsize-unsigned n)" zwordsize "-1"
            "i+unsigned n"])
          (use width_positive source_range in linarith)+
      have mask_true: "testbit mone (i+unsigned n)"
        by (rule bits_mone[OF source_range])
      show ?thesis using left right rotated mask True rotated_index mask_true by simp
    next
      case False
      show ?thesis using left right mask False by simp
    qed
  qed
qed

lemma rol_zero: "rol x zero = x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  have index: "(i-unsigned zero) mod zwordsize = i"
    using range width_positive by (simp add: unsigned_zero mod_pos_pos_trivial)
  show "testbit (rol x zero) i = testbit x i"
    using bits_rol[OF range, of x zero] index by simp
qed

lemma bitwise_binop_rol:
  assumes bit_spec:
      "\<And>x y i. 0 \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
        testbit (f x y) i = f' (testbit x i) (testbit y i)"
  shows "rol (f x y) n = f (rol x n) (rol y n)"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  let ?j = "(i-unsigned n) mod zwordsize"
  have j_range: "0 \<le> ?j" "?j < zwordsize" using width_positive by simp_all
  have lhs: "testbit (rol (f x y) n) i = testbit (f x y) ?j"
    by (rule bits_rol[OF range])
  have lhs_inner:
      "testbit (f x y) ?j = f' (testbit x ?j) (testbit y ?j)"
    by (rule bit_spec[OF j_range])
  have rhs:
      "testbit (f (rol x n) (rol y n)) i =
       f' (testbit (rol x n) i) (testbit (rol y n) i)"
    by (rule bit_spec[OF range])
  show "testbit (rol (f x y) n) i = testbit (f (rol x n) (rol y n)) i"
    using lhs lhs_inner rhs bits_rol[OF range, of x n]
      bits_rol[OF range, of y n] by simp
qed

lemma rol_and:
  "rol (and x y) n = and (rol x n) (rol y n)"
  by (rule bitwise_binop_rol[where f="and" and f'="(\<and>)", OF bits_and])

lemma rol_or:
  "rol (or x y) n = or (rol x n) (rol y n)"
  by (rule bitwise_binop_rol[where f="or" and f'="(\<or>)", OF bits_or])

lemma rol_xor:
  "rol (xor x y) n = xor (rol x n) (rol y n)"
  by (rule bitwise_binop_rol[where f="xor" and f'="(\<noteq>)", OF bits_xor])

lemma bits_zero_ext_for_shifts:
  assumes "0 \<le> i"
  shows "testbit (zero_ext n x) i =
    (if i < n then testbit x i else False)"
proof (cases "i < zwordsize")
  case True
  show ?thesis unfolding zero_ext_def
    using testbit_repr[of i "Zzero_ext n (unsigned x)"]
      Zbits.Zzero_ext_spec[of i n "unsigned x"] assms True
    by (simp add: testbit_def)
next
  case False
  have result_above: "\<not> testbit (zero_ext n x) i"
    by (rule bits_above) (use False in simp)
  have source_above: "\<not> testbit x i"
    by (rule bits_above) (use False in simp)
  show ?thesis using result_above source_above False by simp
qed

lemma bits_sign_ext_for_shifts:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit (sign_ext n x) i =
    testbit x (if i < n then i else n-1)"
  unfolding sign_ext_def
  using testbit_repr[OF assms, of "Zsign_ext n (unsigned x)"]
    Zbits.Zsign_ext_spec[of i n "unsigned x"] assms
  by (simp add: testbit_def)

lemma rol_rol:
  assumes "zwordsize dvd modulus"
  shows "rol (rol x n) m = rol x (modu (add n m) iwordsize)"
proof -
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  have amount:
      "unsigned (modu (add n m) iwordsize) =
       (unsigned n + unsigned m) mod zwordsize"
    by (rule rotation_sum_amount[OF assms])
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    let ?j = "(i-unsigned m) mod zwordsize"
    have j_range: "0 \<le> ?j" "?j < zwordsize" using width_positive by simp_all
    have outer: "testbit (rol (rol x n) m) i = testbit (rol x n) ?j"
      by (rule bits_rol[OF range])
    have inner:
        "testbit (rol x n) ?j = testbit x ((?j-unsigned n) mod zwordsize)"
      by (rule bits_rol[OF j_range])
    have target:
        "testbit (rol x (modu (add n m) iwordsize)) i =
         testbit x ((i-unsigned (modu (add n m) iwordsize)) mod zwordsize)"
      by (rule bits_rol[OF range])
    have index:
        "((?j-unsigned n) mod zwordsize) =
         (i-((unsigned n+unsigned m) mod zwordsize)) mod zwordsize"
      by (simp add: mod_simps algebra_simps)
    show "testbit (rol (rol x n) m) i =
        testbit (rol x (modu (add n m) iwordsize)) i"
      using outer inner target amount index by simp
  qed
qed

lemma rolm_zero: "rolm x zero m = and x m"
  by (simp add: rolm_def rol_zero)

lemma rolm_rolm:
  assumes "zwordsize dvd modulus"
  shows "rolm (rolm x n1 m1) n2 m2 =
    rolm x (modu (add n1 n2) iwordsize) (and (rol m1 n2) m2)"
proof -
  have "rolm (rolm x n1 m1) n2 m2 =
      and (rol (and (rol x n1) m1) n2) m2"
    by (simp add: rolm_def)
  also have "... = and (and (rol (rol x n1) n2) (rol m1 n2)) m2"
    using rol_and[of "rol x n1" m1 n2] by simp
  also have "... = and (rol (rol x n1) n2) (and (rol m1 n2) m2)"
    by (rule and_assoc)
  also have "... = and (rol x (modu (add n1 n2) iwordsize))
      (and (rol m1 n2) m2)"
    using rol_rol[OF assms, of x n1 n2] by simp
  also have "... = rolm x (modu (add n1 n2) iwordsize)
      (and (rol m1 n2) m2)"
    by (simp add: rolm_def)
  finally show ?thesis .
qed

lemma or_rolm:
  "or (rolm x n m1) (rolm x n m2) = rolm x n (or m1 m2)"
  unfolding rolm_def by (rule sym, rule and_or_distrib)

lemma ror_rol:
  assumes "ltu y iwordsize"
  shows "ror x y = rol x (sub iwordsize y)"
proof -
  have amount: "unsigned (sub iwordsize y) = zwordsize-unsigned y"
    by (rule unsigned_iwordsize_sub[OF assms])
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have index:
        "(i-(zwordsize-unsigned y)) mod zwordsize =
         (i+unsigned y) mod zwordsize"
      by (simp add: mod_simps algebra_simps)
    show "testbit (ror x y) i = testbit (rol x (sub iwordsize y)) i"
      using bits_ror[OF range, of x y]
        bits_rol[OF range, of x "sub iwordsize y"] amount index by simp
  qed
qed

lemma ror_rol_neg:
  assumes "zwordsize dvd modulus"
  shows "ror x y = rol x (neg y)"
proof -
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  have neg_related_modulus:
      "Zbits.eqmod modulus (- unsigned y) (unsigned (neg y))"
    using eqm_unsigned_repr[of "- unsigned y"]
    by (simp add: neg_def eqm_def)
  have neg_related_width:
      "Zbits.eqmod zwordsize (- unsigned y) (unsigned (neg y))"
    by (rule Zbits.eqmod_divides[OF neg_related_modulus assms])
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have index_related:
        "Zbits.eqmod zwordsize (i-unsigned (neg y)) (i-(-unsigned y))"
      by (rule Zbits.eqmod_sub[OF Zbits.eqmod_refl
            Zbits.eqmod_sym[OF neg_related_width]])
    have index:
        "(i-unsigned (neg y)) mod zwordsize =
         (i+unsigned y) mod zwordsize"
      using Zbits.eqmod_mod_eq[OF width_positive index_related]
      by (simp add: algebra_simps)
    show "testbit (ror x y) i = testbit (rol x (neg y)) i"
      using bits_ror[OF range, of x y] bits_rol[OF range, of x "neg y"] index
      by simp
  qed
qed

lemma or_ror:
  assumes "ltu y iwordsize" "ltu z iwordsize" "add y z = iwordsize"
  shows "ror x z = or (shl x y) (shru x z)"
proof -
  have y_range: "0 \<le> unsigned y" "unsigned y < zwordsize"
    using ltu_iwordsize_inv[OF assms(1)] by auto
  have z_range: "0 \<le> unsigned z" "unsigned z < zwordsize"
    using ltu_iwordsize_inv[OF assms(2)] by auto
  have sum_value: "unsigned (add y z) = unsigned y + unsigned z"
  proof -
    have nonnegative: "0 \<le> unsigned y + unsigned z"
      using y_range z_range by linarith
    have upper: "unsigned y + unsigned z \<le> max_unsigned"
      using y_range z_range two_wordsize_max_unsigned by linarith
    show ?thesis unfolding add_def by (rule unsigned_repr[OF nonnegative upper])
  qed
  have sum_width: "unsigned y + unsigned z = zwordsize"
    using assms(3) sum_value unsigned_repr_wordsize by simp
  have width_positive: "0 < zwordsize" using wordsize_pos by (simp add: zwordsize_def)
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have rotated:
        "testbit (ror x z) i = testbit x ((i+unsigned z) mod zwordsize)"
      by (rule bits_ror[OF range])
    have target:
        "testbit (or (shl x y) (shru x z)) i =
         (testbit (shl x y) i \<or> testbit (shru x z) i)"
      by (rule bits_or[OF range])
    have left:
        "testbit (shl x y) i =
         (if i < unsigned y then False else testbit x (i-unsigned y))"
      by (rule bits_shl[OF range])
    have right:
        "testbit (shru x z) i =
         (if i+unsigned z < zwordsize then testbit x (i+unsigned z) else False)"
      by (rule bits_shru[OF range])
    show "testbit (ror x z) i = testbit (or (shl x y) (shru x z)) i"
    proof (cases "i < unsigned y")
      case True
      have source_range: "0 \<le> i+unsigned z" "i+unsigned z < zwordsize"
        using range z_range True sum_width by linarith+
      have direct: "(i+unsigned z) mod zwordsize = i+unsigned z"
        by (rule mod_pos_pos_trivial[OF source_range(1)])
          (use source_range width_positive in linarith)
      show ?thesis using rotated target left right True direct source_range by simp
    next
      case False
      have wrapped_range:
          "0 \<le> i+unsigned z-zwordsize" "i+unsigned z-zwordsize < zwordsize"
        using range z_range False sum_width by linarith+
      have wrapped: "(i+unsigned z) mod zwordsize = i+unsigned z-zwordsize"
        by (rule int_mod_pos_eq[of "i+unsigned z" zwordsize 1
            "i+unsigned z-zwordsize"])
          (use width_positive wrapped_range in linarith)+
      have source_index: "i+unsigned z-zwordsize = i-unsigned y"
        using sum_width by linarith
      have no_right: "\<not> i+unsigned z < zwordsize"
        using False sum_width by linarith
      show ?thesis using rotated target left right False wrapped source_index no_right
        by simp
    qed
  qed
qed

lemma is_power2_inv:
  assumes recognized: "is_power2 n = Some logarithm"
  obtains raw where
    "Z_is_power2 (unsigned n) = Some raw"
    "logarithm = repr raw"
    "0 \<le> raw"
    "raw < zwordsize"
proof -
  obtain raw where raw_result: "Z_is_power2 (unsigned n) = Some raw"
    and logarithm_def: "logarithm = repr raw"
    using recognized unfolding is_power2_def
    by (cases "Z_is_power2 (unsigned n)"; auto)
  have raw_nonnegative: "0 \<le> raw"
    by (rule Zbits.Z_is_power2_nonneg[OF raw_result])
  have sound:
      "unsigned n = two_p raw \<and> raw = Zlog2 (unsigned n)"
    by (rule Zbits.Z_is_power2_sound[OF raw_result])
  have power: "unsigned n = two_p raw"
    by (rule conjunct1[OF sound])
  have zwordsize_nonnegative: "0 \<le> zwordsize"
    by (simp add: zwordsize_def)
  have power_below: "two_p raw < two_p zwordsize"
    using unsigned_range[of n] power modulus_power by linarith
  have raw_below: "raw < zwordsize"
  proof (rule ccontr)
    assume "\<not> raw < zwordsize"
    then have "zwordsize \<le> raw" by simp
    then have "two_p zwordsize \<le> two_p raw"
      by (rule two_p_monotone[OF zwordsize_nonnegative])
    with power_below show False by simp
  qed
  show thesis
    by (rule that[OF raw_result logarithm_def raw_nonnegative raw_below])
qed

lemma is_power2_rng:
  assumes "is_power2 n = Some logarithm"
  shows "0 \<le> unsigned logarithm \<and> unsigned logarithm < zwordsize"
proof -
  obtain raw where logarithm_def: "logarithm = repr raw"
    and raw_nonnegative: "0 \<le> raw"
    and raw_below: "raw < zwordsize"
    by (rule is_power2_inv[OF assms])
  have zwordsize_below_modulus: "zwordsize < modulus"
    using wordsize_pos by (simp add: zwordsize_def modulus_def)
  have raw_max: "raw \<le> max_unsigned"
    using raw_below zwordsize_below_modulus
    by (simp add: max_unsigned_def; linarith)
  have "unsigned logarithm = raw"
    using logarithm_def unsigned_repr[OF raw_nonnegative raw_max] by simp
  then show ?thesis using raw_nonnegative raw_below by simp
qed

lemma is_power2_range:
  assumes "is_power2 n = Some logarithm"
  shows "ltu logarithm iwordsize"
  using is_power2_rng[OF assms] unsigned_repr_wordsize
  by (simp add: ltu_def)

lemma is_power2_correct:
  assumes "is_power2 n = Some logarithm"
  shows "unsigned n = two_p (unsigned logarithm)"
proof -
  obtain raw where raw_result: "Z_is_power2 (unsigned n) = Some raw"
    and logarithm_def: "logarithm = repr raw"
    and raw_nonnegative: "0 \<le> raw"
    and raw_below: "raw < zwordsize"
    by (rule is_power2_inv[OF assms])
  have sound:
      "unsigned n = two_p raw \<and> raw = Zlog2 (unsigned n)"
    by (rule Zbits.Z_is_power2_sound[OF raw_result])
  have power: "unsigned n = two_p raw"
    by (rule conjunct1[OF sound])
  have zwordsize_below_modulus: "zwordsize < modulus"
    using wordsize_pos by (simp add: zwordsize_def modulus_def)
  have raw_max: "raw \<le> max_unsigned"
    using raw_below zwordsize_below_modulus
    by (simp add: max_unsigned_def; linarith)
  have unsigned_logarithm: "unsigned logarithm = raw"
    using logarithm_def unsigned_repr[OF raw_nonnegative raw_max] by simp
  show ?thesis using power unsigned_logarithm by simp
qed

lemma two_p_range:
  assumes "0 \<le> n" "n < zwordsize"
  shows "0 \<le> two_p n \<and> two_p n \<le> max_unsigned"
proof -
  have zwordsize_nonnegative: "0 \<le> zwordsize"
    by (simp add: zwordsize_def)
  have strict: "two_p n < two_p zwordsize"
    by (rule two_p_monotone_strict[OF assms])
  have positive: "0 < two_p n"
    using assms by (simp add: two_p_def)
  show ?thesis using strict positive modulus_power
    by (simp add: max_unsigned_def)
qed

lemma is_power2_two_p:
  assumes "0 \<le> n" "n < zwordsize"
  shows "is_power2 (repr (two_p n)) = Some (repr n)"
proof -
  have power_range: "0 \<le> two_p n \<and> two_p n \<le> max_unsigned"
    by (rule two_p_range[OF assms])
  have power_unsigned: "unsigned (repr (two_p n)) = two_p n"
    by (rule unsigned_repr) (use power_range in simp)+
  have recognized: "Z_is_power2 (two_p n) = Some n"
    by (rule Zbits.Z_is_power2_complete[OF assms(1)])
  show ?thesis unfolding is_power2_def
    using power_unsigned recognized by simp
qed

lemma shl_mul_two_p:
  "shl x y = mul x (repr (two_p (unsigned y)))"
proof -
  have shift_nonnegative: "0 \<le> unsigned y"
    using unsigned_range[of y] by simp
  have shifted:
      "push_bit (nat (unsigned y)) (unsigned x) =
       unsigned x * two_p (unsigned y)"
    by (rule Zbits.Zshiftl_mul_two_p[OF shift_nonnegative])
  have normalized_power:
      "eqm (two_p (unsigned y)) (unsigned (repr (two_p (unsigned y))))"
    by (rule eqm_unsigned_repr)
  have product_related:
      "eqm (unsigned x * two_p (unsigned y))
        (unsigned x * unsigned (repr (two_p (unsigned y))))"
    by (rule eqm_mult[OF eqm_refl normalized_power])
  show ?thesis unfolding shl_def mul_def shifted
    by (rule eqm_samerepr[OF product_related])
qed

lemma shl_one_two_p:
  "shl one y = repr (two_p (unsigned y))"
proof -
  have "shl one y = mul one (repr (two_p (unsigned y)))"
    by (rule shl_mul_two_p)
  also have "... = mul (repr (two_p (unsigned y))) one"
    by (rule mul_commut)
  also have "... = repr (two_p (unsigned y))"
    by (rule mul_one)
  finally show ?thesis .
qed

lemma shl_mul: "shl x y = mul x (shl one y)"
  using shl_mul_two_p[of x y] shl_one_two_p[of y] by simp

lemma mul_pow2:
  assumes "is_power2 n = Some logarithm"
  shows "mul x n = shl x logarithm"
proof -
  have power: "unsigned n = two_p (unsigned logarithm)"
    by (rule is_power2_correct[OF assms])
  have n_repr: "n = repr (unsigned n)" by (rule sym, rule repr_unsigned)
  have shifted:
      "shl x logarithm = mul x (repr (two_p (unsigned logarithm)))"
    by (rule shl_mul_two_p)
  show ?thesis using power n_repr shifted by simp
qed

lemma shifted_or_is_add:
  assumes "0 \<le> n" "n < zwordsize" "unsigned y < two_p n"
  shows "or (shl x (repr n)) y = repr (unsigned x * two_p n + unsigned y)"
proof -
  have shift_upper: "n \<le> max_unsigned"
    using assms wordsize_max_unsigned by linarith
  have shift_value: "unsigned (repr n) = n"
    by (rule unsigned_repr[OF assms(1) shift_upper])
  have shifted_value:
      "shl x (repr n) = repr (unsigned x * two_p n)"
  proof -
    have raw:
        "push_bit (nat n) (unsigned x) = unsigned x * two_p n"
      by (rule Zbits.Zshiftl_mul_two_p[OF assms(1)])
    show ?thesis unfolding shl_def using shift_value raw by simp
  qed
  have disjoint: "and (shl x (repr n)) y = zero"
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have and_bit:
        "testbit (and (shl x (repr n)) y) i =
         (testbit (shl x (repr n)) i \<and> testbit y i)"
      by (rule bits_and[OF range])
    have shift_bit:
        "testbit (shl x (repr n)) i =
         (if i < n then False else testbit x (i-n))"
      unfolding shl_def
      using testbit_repr[OF range,
          of "push_bit (nat (unsigned (repr n))) (unsigned x)"]
        Zbits.Ztestbit_push_bit[OF range(1) assms(1), of "unsigned x"]
        shift_value
      by (simp add: testbit_def)
    show "testbit (and (shl x (repr n)) y) i = testbit zero i"
    proof (cases "i < n")
      case True
      then show ?thesis using and_bit shift_bit bits_zero[of i] by simp
    next
      case False
      have n_cast: "int (nat n) = n" using assms(1) by simp
      have y_nonnegative: "0 \<le> unsigned y" using unsigned_range[of y] by simp
      have y_below: "unsigned y < two_power_nat (nat n)"
        using assms(3) n_cast by (simp add: two_power_nat_two_p)
      have y_zero: "\<not> testbit y i"
        unfolding testbit_def
        by (rule Zbits.Ztestbit_above[OF y_nonnegative y_below])
          (use False n_cast in simp)
      show ?thesis using and_bit y_zero bits_zero[of i] by simp
    qed
  qed
  have add_or: "add (shl x (repr n)) y = or (shl x (repr n)) y"
    by (rule add_is_or[OF disjoint])
  have shifted_related:
      "eqm (unsigned (shl x (repr n))) (unsigned x * two_p n)"
  proof -
    have normalized:
        "eqm (unsigned x * two_p n)
          (unsigned (repr (unsigned x * two_p n)))"
      by (rule eqm_unsigned_repr)
    have reversed:
        "eqm (unsigned (repr (unsigned x * two_p n)))
          (unsigned x * two_p n)"
      by (rule eqm_sym[OF normalized])
    show ?thesis using shifted_value reversed by simp
  qed
  have sum_related:
      "eqm (unsigned (shl x (repr n)) + unsigned y)
        (unsigned x * two_p n + unsigned y)"
    by (rule eqm_add[OF shifted_related eqm_refl])
  have add_value:
      "add (shl x (repr n)) y = repr (unsigned x * two_p n + unsigned y)"
    unfolding add_def by (rule eqm_samerepr[OF sum_related])
  show ?thesis using add_or add_value by simp
qed

lemma shru_div_two_p:
  "shru x y = repr (unsigned x div two_p (unsigned y))"
proof -
  have shift_nonnegative: "0 \<le> unsigned y"
    using unsigned_range[of y] by simp
  have shifted:
      "drop_bit (nat (unsigned y)) (unsigned x) =
       unsigned x div two_p (unsigned y)"
    by (rule Zbits.Zshiftr_div_two_p[OF shift_nonnegative])
  show ?thesis by (simp add: shru_def shifted)
qed

lemma divu_pow2:
  assumes "is_power2 n = Some logarithm"
  shows "divu x n = shru x logarithm"
proof -
  have power: "unsigned n = two_p (unsigned logarithm)"
    by (rule is_power2_correct[OF assms])
  have shifted:
      "shru x logarithm = repr (unsigned x div two_p (unsigned logarithm))"
    by (rule shru_div_two_p)
  show ?thesis unfolding divu_def using power shifted by simp
qed

lemma shr_div_two_p:
  "shr x y = repr (signed x div two_p (unsigned y))"
proof -
  have shift_nonnegative: "0 \<le> unsigned y"
    using unsigned_range[of y] by simp
  have shifted:
      "drop_bit (nat (unsigned y)) (signed x) =
       signed x div two_p (unsigned y)"
    by (rule Zbits.Zshiftr_div_two_p[OF shift_nonnegative])
  show ?thesis by (simp add: shr_def shifted)
qed

lemma divs_pow2:
  assumes "is_power2 n = Some logarithm"
  shows "divs x n = shrx x logarithm"
proof -
  have power: "unsigned n = two_p (unsigned logarithm)"
    by (rule is_power2_correct[OF assms])
  have n_repr: "n = repr (unsigned n)" by (rule sym, rule repr_unsigned)
  have shift_factor: "shl one logarithm = repr (two_p (unsigned logarithm))"
    by (rule shl_one_two_p)
  show ?thesis unfolding shrx_def using power n_repr shift_factor by simp
qed

lemma modu_and:
  assumes recognized: "is_power2 n = Some logarithm"
  shows "modu x n = and x (sub n one)"
proof -
  have logarithm_range:
      "0 \<le> unsigned logarithm \<and> unsigned logarithm < zwordsize"
    by (rule is_power2_rng[OF recognized])
  have logarithm_nonnegative: "0 \<le> unsigned logarithm"
    using logarithm_range by simp
  have power: "unsigned n = two_p (unsigned logarithm)"
    by (rule is_power2_correct[OF recognized])
  have mask_word:
      "sub n one = repr (two_p (unsigned logarithm)-1)"
    unfolding sub_def using power unsigned_one by simp
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have lhs:
        "testbit (modu x n) i =
         (if i < unsigned logarithm then testbit x i else False)"
      unfolding modu_def power
      using testbit_repr[OF range, of "unsigned x mod two_p (unsigned logarithm)"]
        Zbits.Ztestbit_mod_two_p[OF logarithm_nonnegative range(1), of "unsigned x"]
      by (simp add: testbit_def)
    have mask:
        "testbit (repr (two_p (unsigned logarithm)-1)) i =
         (i < unsigned logarithm)"
      using testbit_repr[OF range, of "two_p (unsigned logarithm)-1"]
        Zbits.Ztestbit_two_p_m1[OF range(1) logarithm_nonnegative] by simp
    have rhs:
        "testbit (and x (sub n one)) i =
         (testbit x i \<and> i < unsigned logarithm)"
      using bits_and[OF range, of x "sub n one"] mask mask_word by simp
    show "testbit (modu x n) i = testbit (and x (sub n one)) i"
      using lhs rhs by (cases "i < unsigned logarithm"; simp)
  qed
qed

lemma shrx_zero:
  assumes "1 < zwordsize"
  shows "shrx x zero = x"
  unfolding shrx_def shl_zero by (rule divs_one[OF assms])

theorem shrx_shr:
  assumes shift_bound: "ltu y (repr (zwordsize-1))"
  shows "shrx x y =
    shr (if lt x zero then add x (sub (shl one y) one) else x) y"
proof -
  let ?u = "unsigned y"
  let ?p = "two_p ?u"
  have predecessor_nonnegative: "0 \<le> zwordsize-1"
    using wordsize_pos by (simp add: zwordsize_def)
  have predecessor_upper: "zwordsize-1 \<le> max_unsigned"
    using wordsize_max_unsigned by linarith
  have limit_unsigned: "unsigned (repr (zwordsize-1)) = zwordsize-1"
    by (rule unsigned_repr[OF predecessor_nonnegative predecessor_upper])
  have shift_range: "0 \<le> ?u" "?u < zwordsize-1"
    using ltu_inv[OF shift_bound] limit_unsigned unsigned_range[of y] by auto
  have wide_enough: "1 < zwordsize" using shift_range by linarith
  have power_positive: "0 < ?p"
    using shift_range by (simp add: two_p_def)
  have power_below_half: "?p < half_modulus"
    using two_p_monotone_strict[OF shift_range]
    by (simp add: half_modulus_power)
  have power_upper: "?p \<le> max_signed"
    using power_below_half by (simp add: max_signed_def)
  have shift_word: "shl one y = repr ?p"
    by (rule shl_one_two_p)
  have shift_signed: "signed (shl one y) = ?p"
    unfolding shift_word
    by (rule signed_repr) (use power_positive power_upper min_signed_neg in linarith)+
  have left_form: "shrx x y = repr (zquot (signed x) ?p)"
    unfolding shrx_def divs_def using shift_signed by simp
  show ?thesis
  proof (cases "signed x < 0")
    case True
    have negative_test: "lt x zero"
      using True by (simp add: lt_def signed_zero)
    have correction_signed: "signed (sub (shl one y) one) = ?p-1"
    proof -
      have correction_word: "sub (shl one y) one = repr (?p-1)"
        unfolding sub_signed using shift_signed signed_one[OF wide_enough] by simp
      have correction_lower: "min_signed \<le> ?p-1"
        using power_positive min_signed_neg by linarith
      have correction_upper: "?p-1 \<le> max_signed"
        using power_upper by linarith
      show ?thesis unfolding correction_word
        by (rule signed_repr[OF correction_lower correction_upper])
    qed
    have adjusted_lower: "min_signed \<le> signed x + (?p-1)"
      using signed_range[of x] power_positive by linarith
    have adjusted_upper: "signed x + (?p-1) \<le> max_signed"
      using True power_below_half
      by (simp add: max_signed_def; linarith)
    have adjusted_signed:
        "signed (add x (sub (shl one y) one)) = signed x + ?p-1"
    proof -
      have adjusted_word:
          "add x (sub (shl one y) one) = repr (signed x + (?p-1))"
        unfolding add_signed using correction_signed by simp
      show ?thesis unfolding adjusted_word
        using signed_repr[OF adjusted_lower adjusted_upper] by simp
    qed
    have quotient:
        "zquot (signed x) ?p = (signed x + ?p - 1) div ?p"
      using Zbits.Zquot_Zdiv[OF power_positive, of "signed x"] True by simp
    show ?thesis
      using left_form negative_test adjusted_signed quotient shr_div_two_p[of
          "add x (sub (shl one y) one)" y]
      by simp
  next
    case False
    have negative_test: "\<not> lt x zero"
      using False by (simp add: lt_def signed_zero)
    have quotient: "zquot (signed x) ?p = signed x div ?p"
      using Zbits.Zquot_Zdiv[OF power_positive, of "signed x"] False by simp
    show ?thesis
      using left_form negative_test quotient shr_div_two_p[of x y] by simp
  qed
qed

lemma shrx_correction_mask:
  assumes shift_bound: "ltu y (repr (zwordsize-1))"
  shows "shru mone (sub iwordsize y) = sub (shl one y) one"
proof -
  let ?u = "unsigned y"
  let ?r = "sub iwordsize y"
  have predecessor_nonnegative: "0 \<le> zwordsize-1"
    using wordsize_pos by (simp add: zwordsize_def)
  have predecessor_upper: "zwordsize-1 \<le> max_unsigned"
    using wordsize_max_unsigned by linarith
  have limit_unsigned: "unsigned (repr (zwordsize-1)) = zwordsize-1"
    by (rule unsigned_repr[OF predecessor_nonnegative predecessor_upper])
  have shift_range: "0 \<le> ?u" "?u < zwordsize-1"
    using ltu_inv[OF shift_bound] limit_unsigned unsigned_range[of y] by auto
  have y_ltu_wordsize: "ltu y iwordsize"
    using shift_range unsigned_repr_wordsize by (simp add: ltu_def)
  have reverse_shift: "unsigned ?r = zwordsize-?u"
    by (rule unsigned_iwordsize_sub[OF y_ltu_wordsize])
  have power_below_modulus: "two_p ?u < modulus"
    using two_p_monotone_strict[of ?u zwordsize] shift_range modulus_power
    by simp
  have power_unsigned: "unsigned (shl one y) = two_p ?u"
  proof -
    have power_nonnegative: "0 \<le> two_p ?u"
      using shift_range by (simp add: two_p_def)
    have power_upper: "two_p ?u \<le> max_unsigned"
      using power_below_modulus by (simp add: max_unsigned_def)
    show ?thesis unfolding shl_one_two_p
      by (rule unsigned_repr[OF power_nonnegative power_upper])
  qed
  have correction_word: "sub (shl one y) one = repr (two_p ?u-1)"
    unfolding sub_def using power_unsigned unsigned_one by simp
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have left:
        "testbit (shru mone ?r) i =
         (if i+unsigned ?r < zwordsize then testbit mone (i+unsigned ?r)
          else False)"
      by (rule bits_shru[OF range])
    have mone_range:
        "i+unsigned ?r < zwordsize \<Longrightarrow>
         testbit mone (i+unsigned ?r)"
    proof -
      assume within: "i+unsigned ?r < zwordsize"
      have nonnegative: "0 \<le> i+unsigned ?r"
        using range reverse_shift shift_range by linarith
      show "testbit mone (i+unsigned ?r)"
        by (rule bits_mone[OF nonnegative within])
    qed
    have right:
        "testbit (sub (shl one y) one) i = (i < ?u)"
      unfolding correction_word
      using testbit_repr[OF range, of "two_p ?u-1"]
        Zbits.Ztestbit_two_p_m1[OF range(1) shift_range(1)] by simp
    have condition: "i+unsigned ?r < zwordsize \<longleftrightarrow> i < ?u"
      using reverse_shift by linarith
    show "testbit (shru mone ?r) i = testbit (sub (shl one y) one) i"
      using left right condition mone_range by (cases "i < ?u"; simp)
  qed
qed

theorem shrx_shr_2:
  assumes shift_bound: "ltu y (repr (zwordsize-1))"
  shows "shrx x y =
    shr (add x (shru (shr x (repr (zwordsize-1))) (sub iwordsize y))) y"
proof -
  have base:
      "shrx x y =
       shr (if lt x zero then add x (sub (shl one y) one) else x) y"
    by (rule shrx_shr[OF shift_bound])
  show ?thesis
  proof (cases "lt x zero")
    case True
    have sign_word: "shr x (repr (zwordsize-1)) = mone"
      using shr_lt_zero[of x] True by simp
    have correction:
        "shru (shr x (repr (zwordsize-1))) (sub iwordsize y) =
         sub (shl one y) one"
      using sign_word shrx_correction_mask[OF shift_bound] by simp
    show ?thesis using base True correction by simp
  next
    case False
    have sign_word: "shr x (repr (zwordsize-1)) = zero"
      using shr_lt_zero[of x] False by simp
    have zero_shift: "shru zero (sub iwordsize y) = zero"
    proof -
      have zero_unsigned: "unsigned (zero::'w Make.int) = 0"
        by (rule unsigned_zero)
      show ?thesis unfolding shru_def using zero_unsigned by (simp add: zero_def)
    qed
    show ?thesis using base False sign_word zero_shift add_zero by simp
  qed
qed

theorem shrx_carry:
  assumes shift_bound: "ltu y (repr (zwordsize-1))"
  shows "shrx x y = add (shr x y) (shr_carry x y)"
proof -
  let ?u = "unsigned y"
  let ?p = "two_p ?u"
  let ?sx = "signed x"
  have predecessor_nonnegative: "0 \<le> zwordsize-1"
    using wordsize_pos by (simp add: zwordsize_def)
  have predecessor_upper: "zwordsize-1 \<le> max_unsigned"
    using wordsize_max_unsigned by linarith
  have limit_unsigned: "unsigned (repr (zwordsize-1)) = zwordsize-1"
    by (rule unsigned_repr[OF predecessor_nonnegative predecessor_upper])
  have shift_range: "0 \<le> ?u" "?u < zwordsize-1"
    using ltu_inv[OF shift_bound] limit_unsigned unsigned_range[of y] by auto
  have power_positive: "0 < ?p" using shift_range by (simp add: two_p_def)
  have power_below_modulus: "?p < modulus"
    using two_p_monotone_strict[of ?u zwordsize] shift_range modulus_power
    by simp
  have power_below_half: "?p < half_modulus"
    using two_p_monotone_strict[of ?u "zwordsize-1"] shift_range
      half_modulus_power by simp
  have power_unsigned: "unsigned (repr ?p) = ?p"
  proof -
    have nonnegative: "0 \<le> ?p" using power_positive by simp
    have upper: "?p \<le> max_unsigned"
      using power_below_modulus by (simp add: max_unsigned_def)
    show ?thesis by (rule unsigned_repr[OF nonnegative upper])
  qed
  have shift_word: "shl one y = repr ?p" by (rule shl_one_two_p)
  have power_signed: "signed (repr ?p) = ?p"
  proof -
    have lower: "min_signed \<le> ?p"
      using power_positive min_signed_neg by linarith
    have upper: "?p \<le> max_signed"
      using power_below_half by (simp add: max_signed_def)
    show ?thesis by (rule signed_repr[OF lower upper])
  qed
  have shift_below_width: "?u < zwordsize" using shift_range by linarith
  have recognized: "is_power2 (repr ?p) = Some y"
    using is_power2_two_p[OF shift_range(1) shift_below_width]
      repr_unsigned[of y]
    by simp
  have masked_as_modulo:
      "and x (sub (shl one y) one) = modu x (repr ?p)"
    using modu_and[OF recognized, of x] shift_word by simp
  have exponent_difference: "0 \<le> zwordsize-?u" using shift_range by linarith
  have nat_sum: "nat zwordsize = nat ?u + nat (zwordsize-?u)"
    using shift_range by simp
  have power_product: "two_p zwordsize = ?p * two_p (zwordsize-?u)"
  proof -
    have "two_p zwordsize = (2::int)^nat zwordsize"
      using wordsize_pos by (simp add: zwordsize_def two_p_def)
    also have "... = (2::int)^(nat ?u + nat (zwordsize-?u))"
      using nat_sum by simp
    also have "... = (2::int)^nat ?u * (2::int)^nat (zwordsize-?u)"
      by (simp add: power_add)
    also have "... = ?p * two_p (zwordsize-?u)"
      using shift_range exponent_difference by (simp add: two_p_def)
    finally show ?thesis .
  qed
  have power_divides: "?p dvd modulus"
    unfolding dvd_def
    by (intro exI[of _ "two_p (zwordsize-?u)"])
      (use modulus_power power_product in simp)
  have signed_unsigned_modulus:
      "Zbits.eqmod modulus ?sx (unsigned x)"
    using eqm_signed_unsigned[of x] by (simp add: eqm_def)
  have signed_unsigned_power:
      "Zbits.eqmod ?p ?sx (unsigned x)"
    by (rule Zbits.eqmod_divides[OF signed_unsigned_modulus power_divides])
  have remainder_equal: "?sx mod ?p = unsigned x mod ?p"
    by (rule Zbits.eqmod_mod_eq[OF power_positive signed_unsigned_power])
  show ?thesis
  proof (cases "?sx < 0")
    case False
    have not_negative: "\<not> lt x zero"
      using False by (simp add: lt_def signed_zero)
    have carry_zero: "shr_carry x y = zero"
      using not_negative by (simp add: shr_carry_def)
    have quotient: "zquot ?sx ?p = ?sx div ?p"
      using Zbits.Zquot_Zdiv[OF power_positive, of ?sx] False by simp
    have shrx_form: "shrx x y = repr (?sx div ?p)"
      unfolding shrx_def divs_def using shift_word power_signed quotient by simp
    show ?thesis using carry_zero add_zero shrx_form shr_div_two_p[of x y] by simp
  next
    case True
    have negative_test: "lt x zero"
      using True by (simp add: lt_def signed_zero)
    let ?r = "?sx mod ?p"
    have unsigned_remainder_range:
        "0 \<le> unsigned x mod ?p" "unsigned x mod ?p < ?p"
      using power_positive by simp_all
    have remainder_repr_unsigned:
        "unsigned (repr (unsigned x mod ?p)) = unsigned x mod ?p"
    proof -
      have upper: "unsigned x mod ?p \<le> max_unsigned"
        using unsigned_remainder_range power_below_modulus
        by (simp add: max_unsigned_def)
      show ?thesis
        by (rule unsigned_repr[OF unsigned_remainder_range(1) upper])
    qed
    have modulo_word: "modu x (repr ?p) = repr (unsigned x mod ?p)"
      unfolding modu_def using power_unsigned by simp
    have modulo_zero_iff: "eq (modu x (repr ?p)) zero = (unsigned x mod ?p = 0)"
      unfolding modulo_word eq_def using remainder_repr_unsigned unsigned_zero by simp
    have carry_form:
        "shr_carry x y = (if ?r = 0 then zero else one)"
      unfolding shr_carry_def using negative_test masked_as_modulo
        modulo_zero_iff remainder_equal by simp
    have shr_form: "shr x y = repr (?sx div ?p)"
      using shr_div_two_p[of x y] by simp
    have quotient_shift:
        "(?sx+?p-1) div ?p = ?sx div ?p + (if ?r=0 then 0 else 1)"
      using Zbits.Zdiv_shift[OF power_positive, of ?sx] by simp
    have shrx_form: "shrx x y = repr ((?sx+?p-1) div ?p)"
    proof -
      have shift_signed: "signed (shl one y) = ?p"
        unfolding shift_word using power_signed by simp
      have quotient:
          "zquot ?sx ?p = (?sx+?p-1) div ?p"
        using Zbits.Zquot_Zdiv[OF power_positive, of ?sx] True by simp
      show ?thesis unfolding shrx_def divs_def using shift_signed quotient by simp
    qed
    show ?thesis
    proof (cases "?r = 0")
      case True
      show ?thesis
        using shrx_form shr_form carry_form quotient_shift True add_zero by simp
    next
      case False
      have add_one:
          "add (repr (?sx div ?p)) one = repr (?sx div ?p + 1)"
      proof -
        have quotient_related:
            "eqm (unsigned (repr (?sx div ?p))) (?sx div ?p)"
          by (rule eqm_sym[OF eqm_unsigned_repr])
        have one_related: "eqm (unsigned one) 1"
        proof -
          have one_value: "unsigned one = 1" by (rule unsigned_one)
          show ?thesis unfolding one_value by (rule eqm_refl)
        qed
        have related:
            "eqm (unsigned (repr (?sx div ?p)) + unsigned one)
              (?sx div ?p + 1)"
          by (rule eqm_add[OF quotient_related one_related])
        show ?thesis unfolding add_def by (rule eqm_samerepr[OF related])
      qed
      show ?thesis
        using shrx_form shr_form carry_form quotient_shift False add_one
        by simp
    qed
  qed
qed

lemma shr_shru_positive:
  assumes "0 \<le> signed x"
  shows "shr x y = shru x y"
proof -
  have unsigned_bound: "unsigned x \<le> max_signed"
    using assms signed_positive by simp
  have same_value: "signed x = unsigned x"
    by (rule signed_eq_unsigned[OF unsigned_bound])
  show ?thesis
    unfolding shr_div_two_p shru_div_two_p using same_value by simp
qed

lemma and_positive:
  assumes "0 \<le> signed y"
  shows "0 \<le> signed (and x y)"
proof -
  have y_bound: "unsigned y \<le> max_signed"
    using assms signed_positive by simp
  have y_below_half: "unsigned y < half_modulus"
    using y_bound by (simp add: max_signed_def)
  have sign_index: "0 \<le> zwordsize-1" "zwordsize-1 < zwordsize"
    using wordsize_pos by (simp_all add: zwordsize_def)
  have y_sign_clear: "\<not> testbit y (zwordsize-1)"
    using sign_bit_of_unsigned[of y] y_below_half by simp
  have result_sign_clear: "\<not> testbit (and x y) (zwordsize-1)"
    using bits_and[OF sign_index, of x y] y_sign_clear by simp
  have result_below_half: "unsigned (and x y) < half_modulus"
    using sign_bit_of_unsigned[of "and x y"] result_sign_clear by simp
  have result_bound: "unsigned (and x y) \<le> max_signed"
    using result_below_half by (simp add: max_signed_def)
  show ?thesis using signed_positive result_bound by simp
qed

theorem shr_and_is_shru_and:
  assumes "lt y zero = False"
  shows "shr (and x y) z = shru (and x y) z"
proof -
  have y_nonnegative: "0 \<le> signed y"
    using assms by (simp add: lt_def signed_zero)
  show ?thesis by (rule shr_shru_positive[OF and_positive[OF y_nonnegative]])
qed

lemma bits_zero_ext:
  assumes "0 \<le> i"
  shows "testbit (zero_ext n x) i =
    (if i < n then testbit x i else False)"
proof (cases "i < zwordsize")
  case True
  show ?thesis unfolding zero_ext_def
    using testbit_repr[of i "Zzero_ext n (unsigned x)"]
      Zbits.Zzero_ext_spec[of i n "unsigned x"] assms True
    by (simp add: testbit_def)
next
  case False
  have result_above: "\<not> testbit (zero_ext n x) i"
    by (rule bits_above) (use False in simp)
  have source_above: "\<not> testbit x i"
    by (rule bits_above) (use False in simp)
  show ?thesis using result_above source_above False by simp
qed

lemma bits_sign_ext:
  assumes "0 \<le> i" "i < zwordsize"
  shows "testbit (sign_ext n x) i =
    testbit x (if i < n then i else n-1)"
  unfolding sign_ext_def
  using testbit_repr[of i "Zsign_ext n (unsigned x)"]
    Zbits.Zsign_ext_spec[of i n "unsigned x"] assms
  by (simp add: testbit_def)

lemma zero_ext_above:
  assumes "zwordsize \<le> n"
  shows "zero_ext n x = x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have "i < n" using range assms by linarith
  then show "testbit (zero_ext n x) i = testbit x i"
    using bits_zero_ext[OF range(1), of n x] by simp
qed

lemma zero_ext_below:
  assumes "n \<le> 0"
  shows "zero_ext n x = zero"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have "\<not> i < n" using range assms by linarith
  then show "testbit (zero_ext n x) i = testbit zero i"
    using bits_zero_ext[OF range(1), of n x] bits_zero[of i] by simp
qed

definition sign_index :: "int \<Rightarrow> int \<Rightarrow> int" where
  "sign_index n i = (if i < n then i else n-1)"

lemma sign_index_nonnegative:
  assumes "0 < n" "0 \<le> i"
  shows "0 \<le> sign_index n i"
  using assms by (cases "i < n") (simp_all add: sign_index_def)

lemma sign_index_below_wordsize:
  assumes "0 < n" "0 \<le> i" "i < zwordsize"
  shows "sign_index n i < zwordsize"
proof (cases "i < n")
  case True
  then show ?thesis
    using assms by (simp add: sign_index_def)
next
  case False
  then have "n \<le> i" by simp
  then show ?thesis
    using assms by (simp add: sign_index_def; linarith)
qed

lemma sign_index_widen:
  assumes "0 < n" "n \<le> n'" "0 \<le> i"
  shows "sign_index n (sign_index n' i) = sign_index n i"
  using assms
  by (cases "i < n"; cases "i < n'"; simp_all add: sign_index_def; linarith)

lemma sign_index_narrow:
  assumes "0 < n" "n \<le> n'" "0 \<le> i"
  shows "sign_index n' (sign_index n i) = sign_index n i"
  using assms
  by (cases "i < n"; simp_all add: sign_index_def; linarith)

lemma sign_ext_above:
  assumes "zwordsize \<le> n"
  shows "sign_ext n x = x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have "i < n" using range assms by linarith
  then show "testbit (sign_ext n x) i = testbit x i"
    using bits_sign_ext[OF range, of n x] by simp
qed

lemma sign_ext_below:
  assumes "n \<le> 0"
  shows "sign_ext n x = zero"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have selected_negative: "(if i < n then i else n-1) < 0"
  proof (cases "i < n")
    case True
    have selected: "(if i < n then i else n-1) = i" using True by simp
    show ?thesis using selected True assms by linarith
  next
    case False
    have selected: "(if i < n then i else n-1) = n-1" using False by simp
    show ?thesis using selected assms by linarith
  qed
  have no_source: "\<not> testbit x (if i < n then i else n-1)"
    by (rule bits_below[OF selected_negative])
  show "testbit (sign_ext n x) i = testbit zero i"
    using bits_sign_ext[OF range, of n x] no_source bits_zero[of i] by simp
qed

lemma zero_ext_and:
  assumes "0 \<le> n"
  shows "zero_ext n x = and x (repr (two_p n - 1))"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have lhs:
      "testbit (zero_ext n x) i = (if i < n then testbit x i else False)"
    by (rule bits_zero_ext[OF range(1)])
  have mask:
      "testbit (repr (two_p n-1)) i = (i < n)"
    using testbit_repr[OF range, of "two_p n-1"]
      Zbits.Ztestbit_two_p_m1[OF range(1) assms] by simp
  have rhs:
      "testbit (and x (repr (two_p n-1))) i =
       (testbit x i \<and> testbit (repr (two_p n-1)) i)"
    by (rule bits_and[OF range])
  show "testbit (zero_ext n x) i = testbit (and x (repr (two_p n-1))) i"
    using lhs mask rhs by (cases "i < n"; simp)
qed

lemma zero_ext_mod:
  assumes "0 \<le> n" "n < zwordsize"
  shows "unsigned (zero_ext n x) = unsigned x mod two_p n"
proof -
  have raw_range:
      "0 \<le> Zzero_ext n (unsigned x) \<and>
       Zzero_ext n (unsigned x) < two_p n"
    by (rule Zbits.Zzero_ext_range[OF assms(1)])
  have power_below: "two_p n < two_p zwordsize"
    by (rule two_p_monotone_strict[OF assms])
  have raw_max: "Zzero_ext n (unsigned x) \<le> max_unsigned"
    using raw_range power_below modulus_power
    by (simp add: max_unsigned_def)
  have exact:
      "unsigned (zero_ext n x) = Zzero_ext n (unsigned x)"
    unfolding zero_ext_def
    by (rule unsigned_repr) (use raw_range raw_max in simp)+
  show ?thesis using exact Zbits.Zzero_ext_mod[OF assms(1), of "unsigned x"]
    by simp
qed

lemma zero_ext_widen:
  assumes "0 \<le> n" "n \<le> n'"
  shows "zero_ext n' (zero_ext n x) = zero_ext n x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have outer:
      "testbit (zero_ext n' (zero_ext n x)) i =
       (if i < n' then testbit (zero_ext n x) i else False)"
    by (rule bits_zero_ext[OF range(1)])
  have inner:
      "testbit (zero_ext n x) i = (if i < n then testbit x i else False)"
    by (rule bits_zero_ext[OF range(1)])
  show "testbit (zero_ext n' (zero_ext n x)) i = testbit (zero_ext n x) i"
    using outer inner assms
    by (cases "i < n"; cases "i < n'"; simp_all; linarith)
qed

lemma sign_ext_widen:
  assumes "0 < n" "n \<le> n'"
  shows "sign_ext n' (sign_ext n x) = sign_ext n x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  let ?j = "sign_index n' i"
  have j_nonnegative: "0 \<le> ?j"
    by (rule sign_index_nonnegative) (use assms range in linarith)+
  have j_below: "?j < zwordsize"
  proof (cases "i < n'")
    case True
    then show ?thesis by (simp add: sign_index_def range)
  next
    case False
    then have "n' \<le> i" by simp
    then show ?thesis using range assms by (simp add: sign_index_def; linarith)
  qed
  have outer:
      "testbit (sign_ext n' (sign_ext n x)) i = testbit (sign_ext n x) ?j"
    using bits_sign_ext[OF range, of n' "sign_ext n x"]
    by (simp add: sign_index_def)
  have inner: "testbit (sign_ext n x) ?j = testbit x (sign_index n ?j)"
    using bits_sign_ext[OF j_nonnegative j_below, of n x]
    by (simp add: sign_index_def)
  have target: "testbit (sign_ext n x) i = testbit x (sign_index n i)"
    using bits_sign_ext[OF range, of n x] by (simp add: sign_index_def)
  have index_eq: "sign_index n ?j = sign_index n i"
    by (rule sign_index_widen[OF assms range(1)])
  show "testbit (sign_ext n' (sign_ext n x)) i = testbit (sign_ext n x) i"
    using outer inner target index_eq by simp
qed

lemma sign_zero_ext_widen:
  assumes "0 \<le> n" "n < n'"
  shows "sign_ext n' (zero_ext n x) = zero_ext n x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  let ?j = "sign_index n' i"
  have n'_positive: "0 < n'" using assms by linarith
  have j_nonnegative: "0 \<le> ?j"
    by (rule sign_index_nonnegative[OF n'_positive range(1)])
  have j_below: "?j < zwordsize"
    by (rule sign_index_below_wordsize[OF n'_positive range])
  have outer:
      "testbit (sign_ext n' (zero_ext n x)) i = testbit (zero_ext n x) ?j"
    using bits_sign_ext[OF range, of n' "zero_ext n x"]
    by (simp add: sign_index_def)
  have inner:
      "testbit (zero_ext n x) ?j = (if ?j < n then testbit x ?j else False)"
    by (rule bits_zero_ext[OF j_nonnegative])
  have target:
      "testbit (zero_ext n x) i = (if i < n then testbit x i else False)"
    by (rule bits_zero_ext[OF range(1)])
  show "testbit (sign_ext n' (zero_ext n x)) i = testbit (zero_ext n x) i"
    using outer inner target assms range
    by (cases "i < n"; cases "i < n'"; simp_all add: sign_index_def; linarith)
qed

lemma zero_ext_narrow:
  assumes "0 \<le> n" "n \<le> n'"
  shows "zero_ext n (zero_ext n' x) = zero_ext n x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have outer:
      "testbit (zero_ext n (zero_ext n' x)) i =
       (if i < n then testbit (zero_ext n' x) i else False)"
    by (rule bits_zero_ext[OF range(1)])
  have inner:
      "testbit (zero_ext n' x) i = (if i < n' then testbit x i else False)"
    by (rule bits_zero_ext[OF range(1)])
  have target:
      "testbit (zero_ext n x) i = (if i < n then testbit x i else False)"
    by (rule bits_zero_ext[OF range(1)])
  show "testbit (zero_ext n (zero_ext n' x)) i = testbit (zero_ext n x) i"
    using outer inner target assms
    by (cases "i < n"; cases "i < n'"; simp_all; linarith)
qed

lemma sign_ext_narrow:
  assumes "0 < n" "n \<le> n'"
  shows "sign_ext n (sign_ext n' x) = sign_ext n x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  let ?j = "sign_index n i"
  have j_nonnegative: "0 \<le> ?j"
    by (rule sign_index_nonnegative[OF assms(1) range(1)])
  have j_below: "?j < zwordsize"
    by (rule sign_index_below_wordsize[OF assms(1) range])
  have outer:
      "testbit (sign_ext n (sign_ext n' x)) i = testbit (sign_ext n' x) ?j"
    using bits_sign_ext[OF range, of n "sign_ext n' x"]
    by (simp add: sign_index_def)
  have inner: "testbit (sign_ext n' x) ?j = testbit x (sign_index n' ?j)"
    using bits_sign_ext[OF j_nonnegative j_below, of n' x]
    by (simp add: sign_index_def)
  have target: "testbit (sign_ext n x) i = testbit x (sign_index n i)"
    using bits_sign_ext[OF range, of n x] by (simp add: sign_index_def)
  have index_eq: "sign_index n' ?j = ?j"
    by (rule sign_index_narrow[OF assms range(1)])
  show "testbit (sign_ext n (sign_ext n' x)) i = testbit (sign_ext n x) i"
    using outer inner target index_eq by simp
qed

lemma zero_sign_ext_narrow:
  assumes "0 < n" "n \<le> n'"
  shows "zero_ext n (sign_ext n' x) = zero_ext n x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have outer:
      "testbit (zero_ext n (sign_ext n' x)) i =
       (if i < n then testbit (sign_ext n' x) i else False)"
    by (rule bits_zero_ext[OF range(1)])
  have inner:
      "testbit (sign_ext n' x) i = testbit x (sign_index n' i)"
    using bits_sign_ext[OF range, of n' x] by (simp add: sign_index_def)
  have target:
      "testbit (zero_ext n x) i = (if i < n then testbit x i else False)"
    by (rule bits_zero_ext[OF range(1)])
  show "testbit (zero_ext n (sign_ext n' x)) i = testbit (zero_ext n x) i"
    using outer inner target assms
    by (cases "i < n"; simp_all add: sign_index_def; linarith)
qed

lemma zero_ext_idem:
  assumes "0 \<le> n"
  shows "zero_ext n (zero_ext n x) = zero_ext n x"
  by (rule zero_ext_widen[OF assms order_refl])

lemma sign_ext_idem:
  assumes "0 < n"
  shows "sign_ext n (sign_ext n x) = sign_ext n x"
  by (rule sign_ext_widen[OF assms order_refl])

lemma sign_ext_zero_ext:
  assumes "0 < n"
  shows "sign_ext n (zero_ext n x) = sign_ext n x"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  let ?j = "sign_index n i"
  have j_nonnegative: "0 \<le> ?j"
    by (rule sign_index_nonnegative[OF assms range(1)])
  have j_below: "?j < zwordsize"
    by (rule sign_index_below_wordsize[OF assms range])
  have outer:
      "testbit (sign_ext n (zero_ext n x)) i = testbit (zero_ext n x) ?j"
    using bits_sign_ext[OF range, of n "zero_ext n x"]
    by (simp add: sign_index_def)
  have inner: "testbit (zero_ext n x) ?j = testbit x ?j"
    using bits_zero_ext[OF j_nonnegative, of n x] assms
    by (simp add: sign_index_def)
  have target: "testbit (sign_ext n x) i = testbit x ?j"
    using bits_sign_ext[OF range, of n x] by (simp add: sign_index_def)
  show "testbit (sign_ext n (zero_ext n x)) i = testbit (sign_ext n x) i"
    using outer inner target by simp
qed

lemma zero_ext_sign_ext:
  assumes "0 < n"
  shows "zero_ext n (sign_ext n x) = zero_ext n x"
  by (rule zero_sign_ext_narrow[OF assms order_refl])

lemma sign_ext_equal_if_zero_equal:
  assumes "0 < n" "zero_ext n x = zero_ext n y"
  shows "sign_ext n x = sign_ext n y"
proof -
  have "sign_ext n (zero_ext n x) = sign_ext n (zero_ext n y)"
    using assms(2) by simp
  then show ?thesis using sign_ext_zero_ext[OF assms(1)] by simp
qed

theorem shru_shl:
  assumes y_bound: "ltu y iwordsize" and z_bound: "ltu z iwordsize"
  shows "shru (shl x y) z =
    (if ltu z y
     then shl (zero_ext (zwordsize-unsigned y) x) (sub y z)
     else zero_ext (zwordsize-unsigned z) (shru x (sub z y)))"
proof -
  let ?Y = "unsigned y"
  let ?Z = "unsigned z"
  have y_range: "0 \<le> ?Y" "?Y < zwordsize"
    using ltu_iwordsize_inv[OF y_bound] by auto
  have z_range: "0 \<le> ?Z" "?Z < zwordsize"
    using ltu_iwordsize_inv[OF z_bound] by auto
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    have lhs:
        "testbit (shru (shl x y) z) i =
         (if i+?Z < zwordsize
          then (if i+?Z < ?Y then False else testbit x (i+?Z-?Y))
          else False)"
    proof -
      have outer:
          "testbit (shru (shl x y) z) i =
           (if i+?Z < zwordsize then testbit (shl x y) (i+?Z) else False)"
        by (rule bits_shru[OF range])
      show ?thesis
      proof (cases "i+?Z < zwordsize")
        case True
        have inner_range: "0 \<le> i+?Z" "i+?Z < zwordsize"
          using range z_range True by linarith+
        have inner:
            "testbit (shl x y) (i+?Z) =
             (if i+?Z < ?Y then False else testbit x (i+?Z-?Y))"
          by (rule bits_shl[OF inner_range])
        show ?thesis using outer inner True by simp
      next
        case False
        show ?thesis using outer False by simp
      qed
    qed
    show "testbit (shru (shl x y) z) i =
      testbit
        (if ltu z y
         then shl (zero_ext (zwordsize-?Y) x) (sub y z)
         else zero_ext (zwordsize-?Z) (shru x (sub z y))) i"
    proof (cases "?Z < ?Y")
      case True
      have z_lt_y: "?Z < ?Y" using True .
      have choice: "ltu z y" using True by (simp add: ltu_def)
      have difference: "unsigned (sub y z) = ?Y-?Z"
        by (rule unsigned_sub_small) (use True y_range in linarith)+
      have shifted:
          "testbit (shl (zero_ext (zwordsize-?Y) x) (sub y z)) i =
           (if i < ?Y-?Z then False
            else testbit (zero_ext (zwordsize-?Y) x) (i-(?Y-?Z)))"
        using bits_shl[OF range, of "zero_ext (zwordsize-?Y) x" "sub y z"]
          difference by simp
      show ?thesis
      proof (cases "i < ?Y-?Z")
        case True
        show ?thesis using lhs shifted choice z_lt_y True by simp
      next
        case False
        have source_index_nonnegative: "0 \<le> i-(?Y-?Z)"
          using False by linarith
        have extension:
            "testbit (zero_ext (zwordsize-?Y) x) (i-(?Y-?Z)) =
             (if i-(?Y-?Z) < zwordsize-?Y
              then testbit x (i-(?Y-?Z)) else False)"
          by (rule bits_zero_ext_for_shifts[OF source_index_nonnegative])
        have extension_condition:
            "i-(?Y-?Z) < zwordsize-?Y \<longleftrightarrow> i+?Z < zwordsize"
          by linarith
        have index_equal: "i-(?Y-?Z) = i+?Z-?Y" by linarith
        have extension_normalized:
            "testbit (zero_ext (zwordsize-?Y) x) (i-(?Y-?Z)) =
             (if i+?Z < zwordsize then testbit x (i+?Z-?Y) else False)"
        proof (cases "i+?Z < zwordsize")
          case True
          have original_in: "i-(?Y-?Z) < zwordsize-?Y"
            using True extension_condition by simp
          have normalized:
              "testbit (zero_ext (zwordsize-?Y) x) (i-(?Y-?Z)) =
               testbit x (i+?Z-?Y)"
          proof -
            have "testbit (zero_ext (zwordsize-?Y) x) (i-(?Y-?Z)) =
                testbit x (i-(?Y-?Z))"
              using extension original_in by simp
            also have "... = testbit x (i+?Z-?Y)"
              by (rule arg_cong[OF index_equal])
            finally show ?thesis .
          qed
          show ?thesis using normalized True by simp
        next
          case False
          have original_out: "\<not> i-(?Y-?Z) < zwordsize-?Y"
            using False extension_condition by simp
          show ?thesis using extension False original_out by simp
        qed
        show ?thesis
          using lhs shifted extension_normalized choice z_lt_y False range
            index_equal by simp
      qed
    next
      case False
      have z_not_lt_y: "\<not> ?Z < ?Y" using False .
      have choice: "\<not> ltu z y" using False by (simp add: ltu_def)
      have difference: "unsigned (sub z y) = ?Z-?Y"
        by (rule unsigned_sub_small) (use False z_range in linarith)+
      have extension:
          "testbit (zero_ext (zwordsize-?Z) (shru x (sub z y))) i =
           (if i < zwordsize-?Z
            then testbit (shru x (sub z y)) i else False)"
        by (rule bits_zero_ext_for_shifts[OF range(1)])
      show ?thesis
      proof (cases "i < zwordsize-?Z")
        case True
        have shifted:
            "testbit (shru x (sub z y)) i =
             (if i+(?Z-?Y) < zwordsize
              then testbit x (i+(?Z-?Y)) else False)"
          using bits_shru[OF range, of x "sub z y"] difference by simp
        have lhs_in: "i+?Z < zwordsize" using True by linarith
        have lhs_not_gap: "\<not> i+?Z < ?Y"
          using z_not_lt_y range by linarith
        have shifted_in: "i+(?Z-?Y) < zwordsize"
          using lhs_in y_range by linarith
        have index_equal: "i+?Z-?Y = i+(?Z-?Y)" by linarith
        show ?thesis
          using lhs extension shifted choice z_not_lt_y True lhs_in
            lhs_not_gap shifted_in index_equal by simp
      next
        case False
        have lhs_out: "\<not> i+?Z < zwordsize" using False by linarith
        show ?thesis
          using lhs extension choice z_not_lt_y False lhs_out by simp
      qed
    qed
  qed
qed

lemma zero_ext_shru_shl:
  assumes "0 < n" "n < zwordsize"
  shows "let y = repr (zwordsize - n) in
    zero_ext n x = shru (shl x y) y"
proof -
  have argument_range:
      "0 \<le> zwordsize - n" "zwordsize - n \<le> max_unsigned"
    using assms wordsize_max_unsigned by linarith+
  have unsigned_y: "unsigned (repr (zwordsize - n)) = zwordsize - n"
    by (rule unsigned_repr[OF argument_range])
  have bounded: "ltu (repr (zwordsize - n)) iwordsize"
    using assms unsigned_y unsigned_repr_wordsize
    by (simp add: ltu_def)
  note expanded = shru_shl[OF bounded bounded, of x]
  show ?thesis using expanded unsigned_y
    by (simp add: ltu_def sub_idem shru_zero)
qed

theorem shr_shl:
  assumes y_bound: "ltu y iwordsize" and z_bound: "ltu z iwordsize"
  shows "shr (shl x y) z =
    (if ltu z y
     then shl (sign_ext (zwordsize-unsigned y) x) (sub y z)
     else sign_ext (zwordsize-unsigned z) (shr x (sub z y)))"
proof -
  let ?Y = "unsigned y"
  let ?Z = "unsigned z"
  have y_range: "0 \<le> ?Y" "?Y < zwordsize"
    using ltu_iwordsize_inv[OF y_bound] by auto
  have z_range: "0 \<le> ?Z" "?Z < zwordsize"
    using ltu_iwordsize_inv[OF z_bound] by auto
  show ?thesis
  proof (rule same_bits_eq)
    fix i
    assume range: "0 \<le> i" "i < zwordsize"
    let ?source_index = "if i+?Z < zwordsize then i+?Z else zwordsize-1"
    have width_positive: "0 < zwordsize"
      using wordsize_pos by (simp add: zwordsize_def)
    have source_index_range: "0 \<le> ?source_index" "?source_index < zwordsize"
      using range z_range width_positive
      by (cases "i+?Z < zwordsize"; simp; linarith)+
    have lhs_outer:
        "testbit (shr (shl x y) z) i = testbit (shl x y) ?source_index"
      by (rule bits_shr[OF range])
    have lhs_inner:
        "testbit (shl x y) ?source_index =
         (if ?source_index < ?Y then False
          else testbit x (?source_index-?Y))"
      by (rule bits_shl[OF source_index_range])
    have lhs:
        "testbit (shr (shl x y) z) i =
         (if ?source_index < ?Y then False
          else testbit x (?source_index-?Y))"
      using lhs_outer lhs_inner by simp
    show "testbit (shr (shl x y) z) i =
      testbit
        (if ltu z y
         then shl (sign_ext (zwordsize-?Y) x) (sub y z)
         else sign_ext (zwordsize-?Z) (shr x (sub z y))) i"
    proof (cases "?Z < ?Y")
      case True
      have z_lt_y: "?Z < ?Y" using True .
      have choice: "ltu z y" using True by (simp add: ltu_def)
      have difference: "unsigned (sub y z) = ?Y-?Z"
        by (rule unsigned_sub_small) (use True y_range in linarith)+
      have shifted:
          "testbit (shl (sign_ext (zwordsize-?Y) x) (sub y z)) i =
           (if i < ?Y-?Z then False
            else testbit (sign_ext (zwordsize-?Y) x) (i-(?Y-?Z)))"
        using bits_shl[OF range, of "sign_ext (zwordsize-?Y) x" "sub y z"]
          difference by simp
      show ?thesis
      proof (cases "i < ?Y-?Z")
        case True
        have source_in: "i+?Z < zwordsize" using True z_lt_y y_range by linarith
        have source_below: "?source_index < ?Y"
          using True source_in by simp
        show ?thesis using lhs shifted choice True source_below by simp
      next
        case False
        have not_below_shift: "\<not> i < ?Y-?Z" using False .
        have extension_index_range:
            "0 \<le> i-(?Y-?Z)" "i-(?Y-?Z) < zwordsize"
          using False range y_range z_range z_lt_y by linarith+
        have extension:
            "testbit (sign_ext (zwordsize-?Y) x) (i-(?Y-?Z)) =
             testbit x
              (if i-(?Y-?Z) < zwordsize-?Y
               then i-(?Y-?Z) else zwordsize-?Y-1)"
          by (rule bits_sign_ext_for_shifts[OF extension_index_range])
        show ?thesis
        proof (cases "i+?Z < zwordsize")
          case True
          have source_not_below: "\<not> ?source_index < ?Y"
              using not_below_shift True by simp
          have extension_in: "i-(?Y-?Z) < zwordsize-?Y"
            using True by linarith
          have index_equal: "i-(?Y-?Z) = i+?Z-?Y" by linarith
          show ?thesis
            using lhs shifted extension choice not_below_shift True source_not_below
              extension_in index_equal by simp
        next
          case False
          have source_out: "\<not> i+?Z < zwordsize" using False .
          have source_not_below: "\<not> ?source_index < ?Y"
            using source_out y_range by simp
          have extension_out: "\<not> i-(?Y-?Z) < zwordsize-?Y"
            using source_out by linarith
          have index_equal:
              "?source_index-?Y = zwordsize-?Y-1"
            using source_out by simp
          have bit_index_equal:
              "testbit x (?source_index-?Y) =
               testbit x (zwordsize-?Y-1)"
            by (rule arg_cong[OF index_equal])
          show ?thesis
            using lhs shifted extension choice not_below_shift source_out
              source_not_below extension_out bit_index_equal by simp
        qed
      qed
    next
      case False
      have z_not_lt_y: "\<not> ?Z < ?Y" using False .
      have choice: "\<not> ltu z y" using False by (simp add: ltu_def)
      have difference: "unsigned (sub z y) = ?Z-?Y"
        by (rule unsigned_sub_small) (use False z_range in linarith)+
      have extension:
          "testbit (sign_ext (zwordsize-?Z) (shr x (sub z y))) i =
           testbit (shr x (sub z y))
            (if i < zwordsize-?Z then i else zwordsize-?Z-1)"
        by (rule bits_sign_ext_for_shifts[OF range])
      show ?thesis
      proof (cases "i+?Z < zwordsize")
        case True
        have extension_in: "i < zwordsize-?Z" using True by linarith
        have shifted:
            "testbit (shr x (sub z y)) i =
             testbit x
              (if i+(?Z-?Y) < zwordsize
               then i+(?Z-?Y) else zwordsize-1)"
          using bits_shr[OF range, of x "sub z y"] difference by simp
        have shifted_in: "i+(?Z-?Y) < zwordsize"
          using True y_range by linarith
        have source_not_below: "\<not> ?source_index < ?Y"
          using z_not_lt_y range True by simp
        have index_equal: "?source_index-?Y = i+(?Z-?Y)"
          using True by simp
        have bit_index_equal:
            "testbit x (?source_index-?Y) = testbit x (i+(?Z-?Y))"
          by (rule arg_cong[OF index_equal])
        show ?thesis
          using lhs extension shifted choice True extension_in shifted_in
            source_not_below bit_index_equal by simp
      next
        case False
        have source_out: "\<not> i+?Z < zwordsize" using False .
        let ?j = "zwordsize-?Z-1"
        have extension_out: "\<not> i < zwordsize-?Z"
          using source_out by linarith
        have j_range: "0 \<le> ?j" "?j < zwordsize"
          using z_range by linarith+
        have shifted:
            "testbit (shr x (sub z y)) ?j =
             testbit x
              (if ?j+(?Z-?Y) < zwordsize
               then ?j+(?Z-?Y) else zwordsize-1)"
          using bits_shr[OF j_range, of x "sub z y"] difference by simp
        have shifted_in: "?j+(?Z-?Y) < zwordsize" using y_range by linarith
        have source_not_below: "\<not> ?source_index < ?Y"
          using source_out y_range by simp
        have index_equal:
            "?source_index-?Y = ?j+(?Z-?Y)"
          using source_out by simp
        have bit_index_equal:
            "testbit x (?source_index-?Y) = testbit x (?j+(?Z-?Y))"
          by (rule arg_cong[OF index_equal])
        show ?thesis
          using lhs extension shifted choice source_out extension_out
            shifted_in source_not_below bit_index_equal by simp
      qed
    qed
  qed
qed

lemma sign_ext_shr_shl:
  assumes "0 < n" "n < zwordsize"
  shows "let y = repr (zwordsize - n) in
    sign_ext n x = shr (shl x y) y"
proof -
  have argument_range:
      "0 \<le> zwordsize - n" "zwordsize - n \<le> max_unsigned"
    using assms wordsize_max_unsigned by linarith+
  have unsigned_y: "unsigned (repr (zwordsize - n)) = zwordsize - n"
    by (rule unsigned_repr[OF argument_range])
  have bounded: "ltu (repr (zwordsize - n)) iwordsize"
    using assms unsigned_y unsigned_repr_wordsize
    by (simp add: ltu_def)
  note expanded = shr_shl[OF bounded bounded, of x]
  show ?thesis using expanded unsigned_y
    by (simp add: ltu_def sub_idem shr_zero)
qed

lemma zero_ext_range:
  assumes "0 \<le> n" "n < zwordsize"
  shows "0 \<le> unsigned (zero_ext n x) \<and>
    unsigned (zero_ext n x) < two_p n"
proof -
  have raw_range:
      "0 \<le> Zzero_ext n (unsigned x) \<and>
       Zzero_ext n (unsigned x) < two_p n"
    by (rule Zbits.Zzero_ext_range[OF assms(1)])
  show ?thesis using zero_ext_mod[OF assms, of x]
    Zbits.Zzero_ext_mod[OF assms(1), of "unsigned x"] raw_range by simp
qed

lemma eqmod_zero_ext:
  assumes "0 \<le> n" "n < zwordsize"
  shows "Zbits.eqmod (two_p n) (unsigned (zero_ext n x)) (unsigned x)"
proof -
  have raw_related:
      "Zbits.eqmod (two_p n) (Zzero_ext n (unsigned x)) (unsigned x)"
    by (rule Zbits.eqmod_Zzero_ext[OF assms(1)])
  have exact:
      "unsigned (zero_ext n x) = Zzero_ext n (unsigned x)"
    using zero_ext_mod[OF assms, of x]
      Zbits.Zzero_ext_mod[OF assms(1), of "unsigned x"] by simp
  show ?thesis using raw_related exact by simp
qed

lemma sign_ext_range:
  assumes "0 < n" "n < zwordsize"
  shows "- two_p (n-1) \<le> signed (sign_ext n x) \<and>
    signed (sign_ext n x) < two_p (n-1)"
proof -
  let ?raw = "Zsign_ext n (unsigned x)"
  have raw_range:
      "- two_p (n-1) \<le> ?raw \<and> ?raw < two_p (n-1)"
    by (rule Zbits.Zsign_ext_range[OF assms(1)])
  have predecessor_nonnegative: "0 \<le> n-1" using assms by linarith
  have predecessor_below: "n-1 < zwordsize-1" using assms by linarith
  have power_below:
      "two_p (n-1) < two_p (zwordsize-1)"
    by (rule two_p_monotone_strict[OF predecessor_nonnegative predecessor_below])
  have raw_signed_range: "min_signed \<le> ?raw \<and> ?raw \<le> max_signed"
    using raw_range power_below half_modulus_power
    by (simp add: min_signed_def max_signed_def; linarith)
  have exact: "signed (repr ?raw) = ?raw"
    by (rule signed_repr) (use raw_signed_range in simp)+
  show ?thesis unfolding sign_ext_def using exact raw_range by simp
qed

lemma eqmod_sign_ext':
  assumes "0 < n" "n < zwordsize"
  shows "Zbits.eqmod (two_p n) (unsigned (sign_ext n x)) (unsigned x)"
proof -
  let ?N = "nat n"
  have n_cast: "int ?N = n" using assms by simp
  have same:
      "\<And>i. 0 \<le> i \<Longrightarrow> i < int ?N \<Longrightarrow>
        Ztestbit (unsigned (sign_ext n x)) i = Ztestbit (unsigned x) i"
  proof -
    fix i
    assume i_nonnegative: "0 \<le> i" and i_below: "i < int ?N"
    have i_below_n: "i < n" using i_below n_cast by simp
    have i_below_word: "i < zwordsize" using i_below_n assms by linarith
    have bit:
        "testbit (sign_ext n x) i = testbit x i"
      using bits_sign_ext[OF i_nonnegative i_below_word, of n x] i_below_n
      by simp
    show "Ztestbit (unsigned (sign_ext n x)) i = Ztestbit (unsigned x) i"
      using bit by (simp add: testbit_def)
  qed
  have related:
      "Zbits.eqmod (two_power_nat ?N)
        (unsigned (sign_ext n x)) (unsigned x)"
    by (rule Zbits.eqmod_same_bits[OF same])
  have modulus_equal: "two_power_nat ?N = two_p n"
    using two_power_nat_two_p[of ?N] n_cast by simp
  show ?thesis using related modulus_equal by simp
qed

lemma eqmod_sign_ext:
  assumes "0 < n" "n < zwordsize"
  shows "Zbits.eqmod (two_p n) (signed (sign_ext n x)) (unsigned x)"
proof -
  have exponent_difference: "0 \<le> zwordsize - n" using assms by linarith
  have n_nonnegative: "0 \<le> n" using assms by linarith
  have zwordsize_nonnegative: "0 \<le> zwordsize"
    by (simp add: zwordsize_def)
  have nat_sum:
      "nat zwordsize = nat n + nat (zwordsize-n)"
    using assms by simp
  have power_product:
      "two_p zwordsize = two_p n * two_p (zwordsize-n)"
  proof -
    have "two_p zwordsize = (2::int) ^ nat zwordsize"
      using zwordsize_nonnegative by (simp add: two_p_def)
    also have "... = (2::int) ^ (nat n + nat (zwordsize-n))"
      using nat_sum by simp
    also have "... = (2::int)^nat n * (2::int)^nat (zwordsize-n)"
      by (simp add: power_add)
    also have "... = two_p n * two_p (zwordsize-n)"
      using n_nonnegative exponent_difference by (simp add: two_p_def)
    finally show ?thesis .
  qed
  have divides: "two_p n dvd modulus"
    unfolding dvd_def
    by (intro exI[of _ "two_p (zwordsize-n)"])
      (use modulus_power power_product in simp)
  have signed_unsigned_modulus:
      "Zbits.eqmod modulus (signed (sign_ext n x)) (unsigned (sign_ext n x))"
    using eqm_signed_unsigned[of "sign_ext n x"] by (simp add: eqm_def)
  have signed_unsigned:
      "Zbits.eqmod (two_p n) (signed (sign_ext n x)) (unsigned (sign_ext n x))"
    by (rule Zbits.eqmod_divides[OF signed_unsigned_modulus divides])
  show ?thesis
    by (rule Zbits.eqmod_trans[OF signed_unsigned eqmod_sign_ext'[OF assms]])
qed

lemma shl_zero_ext:
  assumes "0 \<le> n"
  shows "shl (zero_ext n x) m = zero_ext (n + unsigned m) (shl x m)"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have shift_nonnegative: "0 \<le> unsigned m"
    using unsigned_range[of m] by simp
  have lhs:
      "testbit (shl (zero_ext n x) m) i =
       (if i < unsigned m then False
        else testbit (zero_ext n x) (i-unsigned m))"
    by (rule bits_shl[OF range])
  have rhs_extension:
      "testbit (zero_ext (n+unsigned m) (shl x m)) i =
       (if i < n+unsigned m then testbit (shl x m) i else False)"
    by (rule bits_zero_ext[OF range(1)])
  have rhs_shift:
      "testbit (shl x m) i =
       (if i < unsigned m then False else testbit x (i-unsigned m))"
    by (rule bits_shl[OF range])
  show "testbit (shl (zero_ext n x) m) i =
      testbit (zero_ext (n+unsigned m) (shl x m)) i"
  proof (cases "i < unsigned m")
    case True
    show ?thesis using lhs rhs_extension rhs_shift True by simp
  next
    case False
    have shifted_nonnegative: "0 \<le> i-unsigned m"
      using shift_nonnegative False by linarith
    have inner:
        "testbit (zero_ext n x) (i-unsigned m) =
         (if i-unsigned m < n then testbit x (i-unsigned m) else False)"
      by (rule bits_zero_ext[OF shifted_nonnegative])
    show ?thesis using lhs rhs_extension rhs_shift inner False
      by (cases "i-unsigned m < n"; simp; linarith)
  qed
qed

lemma shl_sign_ext:
  assumes "0 < n"
  shows "shl (sign_ext n x) m = sign_ext (n + unsigned m) (shl x m)"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have shift_nonnegative: "0 \<le> unsigned m"
    using unsigned_range[of m] by simp
  have extended_positive: "0 < n + unsigned m"
    using assms shift_nonnegative by linarith
  let ?outer_index = "sign_index (n+unsigned m) i"
  have outer_nonnegative: "0 \<le> ?outer_index"
    by (rule sign_index_nonnegative[OF extended_positive range(1)])
  have outer_below: "?outer_index < zwordsize"
    by (rule sign_index_below_wordsize[OF extended_positive range])
  have lhs:
      "testbit (shl (sign_ext n x) m) i =
       (if i < unsigned m then False
        else testbit (sign_ext n x) (i-unsigned m))"
    by (rule bits_shl[OF range])
  have rhs_extension:
      "testbit (sign_ext (n+unsigned m) (shl x m)) i =
       testbit (shl x m) ?outer_index"
    using bits_sign_ext[OF range, of "n+unsigned m" "shl x m"]
    by (simp add: sign_index_def)
  have rhs_shift:
      "testbit (shl x m) ?outer_index =
       (if ?outer_index < unsigned m then False
        else testbit x (?outer_index-unsigned m))"
    by (rule bits_shl[OF outer_nonnegative outer_below])
  show "testbit (shl (sign_ext n x) m) i =
      testbit (sign_ext (n+unsigned m) (shl x m)) i"
  proof (cases "i < unsigned m")
    case True
    have index_value: "?outer_index = i"
      using True assms shift_nonnegative by (simp add: sign_index_def; linarith)
    show ?thesis using lhs rhs_extension rhs_shift True index_value by simp
  next
    case False
    have shifted_nonnegative: "0 \<le> i-unsigned m"
      using False shift_nonnegative by linarith
    have shifted_below: "i-unsigned m < zwordsize"
      using range shift_nonnegative by linarith
    have lhs_extension:
        "testbit (sign_ext n x) (i-unsigned m) =
         testbit x (sign_index n (i-unsigned m))"
      using bits_sign_ext[OF shifted_nonnegative shifted_below, of n x]
      by (simp add: sign_index_def)
    have index_not_below: "\<not> ?outer_index < unsigned m"
      using False assms shift_nonnegative
      by (cases "i < n+unsigned m"; simp add: sign_index_def; linarith)
    have index_equal:
        "?outer_index - unsigned m = sign_index n (i-unsigned m)"
      using False assms shift_nonnegative
      by (cases "i < n+unsigned m"; simp add: sign_index_def; linarith)
    show ?thesis
      using lhs rhs_extension rhs_shift lhs_extension False
        index_not_below index_equal by simp
  qed
qed

lemma shru_zero_ext:
  assumes "0 \<le> n"
  shows "shru (zero_ext (n + unsigned m) x) m = zero_ext n (shru x m)"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have shift_nonnegative: "0 \<le> unsigned m"
    using unsigned_range[of m] by simp
  have lhs:
      "testbit (shru (zero_ext (n+unsigned m) x) m) i =
       (if i+unsigned m < zwordsize
        then testbit (zero_ext (n+unsigned m) x) (i+unsigned m) else False)"
    by (rule bits_shru[OF range])
  have rhs_extension:
      "testbit (zero_ext n (shru x m)) i =
       (if i < n then testbit (shru x m) i else False)"
    by (rule bits_zero_ext[OF range(1)])
  have rhs_shift:
      "testbit (shru x m) i =
       (if i+unsigned m < zwordsize then testbit x (i+unsigned m) else False)"
    by (rule bits_shru[OF range])
  show "testbit (shru (zero_ext (n+unsigned m) x) m) i =
      testbit (zero_ext n (shru x m)) i"
  proof (cases "i+unsigned m < zwordsize")
    case True
    have source_nonnegative: "0 \<le> i+unsigned m"
      using range shift_nonnegative by linarith
    have inner:
        "testbit (zero_ext (n+unsigned m) x) (i+unsigned m) =
         (if i+unsigned m < n+unsigned m then testbit x (i+unsigned m)
          else False)"
      by (rule bits_zero_ext[OF source_nonnegative])
    show ?thesis using lhs rhs_extension rhs_shift inner True by simp
  next
    case False
    show ?thesis using lhs rhs_extension rhs_shift False by simp
  qed
qed

lemma shru_zero_ext_0:
  assumes "n \<le> unsigned m"
  shows "shru (zero_ext n x) m = zero"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have shift_nonnegative: "0 \<le> unsigned m"
    using unsigned_range[of m] by simp
  have lhs:
      "testbit (shru (zero_ext n x) m) i =
       (if i+unsigned m < zwordsize
        then testbit (zero_ext n x) (i+unsigned m) else False)"
    by (rule bits_shru[OF range])
  show "testbit (shru (zero_ext n x) m) i = testbit zero i"
  proof (cases "i+unsigned m < zwordsize")
    case True
    have source_nonnegative: "0 \<le> i+unsigned m"
      using range shift_nonnegative by linarith
    have not_below: "\<not> i+unsigned m < n"
      using assms range by linarith
    have inner: "\<not> testbit (zero_ext n x) (i+unsigned m)"
      using bits_zero_ext[OF source_nonnegative, of n x] not_below by simp
    show ?thesis using lhs inner bits_zero[of i] True by simp
  next
    case False
    show ?thesis using lhs bits_zero[of i] False by simp
  qed
qed

lemma shr_sign_ext:
  assumes "0 < n" "n + unsigned m < zwordsize"
  shows "shr (sign_ext (n + unsigned m) x) m = sign_ext n (shr x m)"
proof (rule same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < zwordsize"
  have shift_nonnegative: "0 \<le> unsigned m"
    using unsigned_range[of m] by simp
  have extended_positive: "0 < n + unsigned m"
    using assms shift_nonnegative by linarith
  let ?outer_source = "if i+unsigned m < zwordsize
      then i+unsigned m else zwordsize-1"
  let ?inner_index = "sign_index n i"
  have outer_source_range: "0 \<le> ?outer_source" "?outer_source < zwordsize"
    using range shift_nonnegative wordsize_pos
    by (cases "i+unsigned m < zwordsize"; simp add: zwordsize_def; linarith)+
  have inner_index_nonnegative: "0 \<le> ?inner_index"
    by (rule sign_index_nonnegative[OF assms(1) range(1)])
  have inner_index_below: "?inner_index < zwordsize"
    by (rule sign_index_below_wordsize[OF assms(1) range])
  have inner_index_lt_n: "?inner_index < n"
    using assms range by (simp add: sign_index_def; linarith)
  have inner_shift_below: "?inner_index + unsigned m < zwordsize"
    using inner_index_lt_n assms by linarith
  have lhs_shift:
      "testbit (shr (sign_ext (n+unsigned m) x) m) i =
       testbit (sign_ext (n+unsigned m) x) ?outer_source"
    by (rule bits_shr[OF range])
  have lhs_extension:
      "testbit (sign_ext (n+unsigned m) x) ?outer_source =
       testbit x (sign_index (n+unsigned m) ?outer_source)"
    using bits_sign_ext[OF outer_source_range, of "n+unsigned m" x]
    by (simp add: sign_index_def)
  have rhs_extension:
      "testbit (sign_ext n (shr x m)) i = testbit (shr x m) ?inner_index"
    using bits_sign_ext[OF range, of n "shr x m"]
    by (simp add: sign_index_def)
  have rhs_shift:
      "testbit (shr x m) ?inner_index = testbit x (?inner_index+unsigned m)"
    using bits_shr[OF inner_index_nonnegative inner_index_below, of x m]
      inner_shift_below by simp
  have index_equal:
      "sign_index (n+unsigned m) ?outer_source = ?inner_index+unsigned m"
    using assms range shift_nonnegative
    by (cases "i < n"; cases "i+unsigned m < zwordsize";
        simp add: sign_index_def; linarith)
  show "testbit (shr (sign_ext (n+unsigned m) x) m) i =
      testbit (sign_ext n (shr x m)) i"
    using lhs_shift lhs_extension rhs_extension rhs_shift index_equal by simp
qed

lemma zero_ext_shru_min:
  assumes "ltu n iwordsize"
  shows "zero_ext s (shru x n) =
    zero_ext (min s (zwordsize - unsigned n)) (shru x n)"
proof -
  have shift_range: "0 \<le> unsigned n" "unsigned n < zwordsize"
    using ltu_iwordsize_inv[OF assms] by auto
  let ?limit = "zwordsize - unsigned n"
  show ?thesis
  proof (cases "s \<le> ?limit")
    case True
    then show ?thesis by (simp add: min_def)
  next
    case False
    have limit_lt_s: "?limit < s" using False by simp
    have min_value: "min s ?limit = ?limit" using False by (simp add: min_def)
    show ?thesis unfolding min_value
    proof (rule same_bits_eq)
      fix i
      assume range: "0 \<le> i" "i < zwordsize"
      have left:
          "testbit (zero_ext s (shru x n)) i =
           (if i < s then testbit (shru x n) i else False)"
        by (rule bits_zero_ext[OF range(1)])
      have right:
          "testbit (zero_ext ?limit (shru x n)) i =
           (if i < ?limit then testbit (shru x n) i else False)"
        by (rule bits_zero_ext[OF range(1)])
      have shifted:
          "testbit (shru x n) i =
           (if i+unsigned n < zwordsize then testbit x (i+unsigned n) else False)"
        by (rule bits_shru[OF range])
      show "testbit (zero_ext s (shru x n)) i =
          testbit (zero_ext ?limit (shru x n)) i"
      proof (cases "i < ?limit")
        case True
        have "i < s" using True limit_lt_s by linarith
        then show ?thesis using left right True by simp
      next
        case False
        have no_shift: "\<not> i+unsigned n < zwordsize"
          using False by linarith
        show ?thesis using left right shifted False no_shift
          by (cases "i < s"; simp)
      qed
    qed
  qed
qed

lemma sign_ext_shr_min:
  assumes "ltu n iwordsize"
  shows "sign_ext s (shr x n) =
    sign_ext (min s (zwordsize - unsigned n)) (shr x n)"
proof -
  have shift_range: "0 \<le> unsigned n" "unsigned n < zwordsize"
    using ltu_iwordsize_inv[OF assms] by auto
  let ?limit = "zwordsize - unsigned n"
  have limit_positive: "0 < ?limit" using shift_range by linarith
  show ?thesis
  proof (cases "s \<le> ?limit")
    case True
    then show ?thesis by (simp add: min_def)
  next
    case False
    have limit_lt_s: "?limit < s" using False by simp
    have s_positive: "0 < s" using limit_positive limit_lt_s by linarith
    have min_value: "min s ?limit = ?limit" using False by (simp add: min_def)
    show ?thesis unfolding min_value
    proof (rule same_bits_eq)
      fix i
      assume range: "0 \<le> i" "i < zwordsize"
      let ?left_index = "sign_index s i"
      let ?right_index = "sign_index ?limit i"
      have left_range: "0 \<le> ?left_index" "?left_index < zwordsize"
        by (rule sign_index_nonnegative[OF s_positive range(1)],
            rule sign_index_below_wordsize[OF s_positive range])
      have right_range: "0 \<le> ?right_index" "?right_index < zwordsize"
        by (rule sign_index_nonnegative[OF limit_positive range(1)],
            rule sign_index_below_wordsize[OF limit_positive range])
      have left_extension:
          "testbit (sign_ext s (shr x n)) i = testbit (shr x n) ?left_index"
        using bits_sign_ext[OF range, of s "shr x n"]
        by (simp add: sign_index_def)
      have right_extension:
          "testbit (sign_ext ?limit (shr x n)) i = testbit (shr x n) ?right_index"
        using bits_sign_ext[OF range, of ?limit "shr x n"]
        by (simp add: sign_index_def)
      show "testbit (sign_ext s (shr x n)) i =
          testbit (sign_ext ?limit (shr x n)) i"
      proof (cases "i < ?limit")
        case True
        have left_index: "?left_index = i"
          using True limit_lt_s by (simp add: sign_index_def)
        have right_index: "?right_index = i"
          using True by (simp add: sign_index_def)
        show ?thesis using left_extension right_extension left_index right_index by simp
      next
        case False
        have right_index: "?right_index = ?limit-1"
          using False by (simp add: sign_index_def)
        have right_sum: "?right_index + unsigned n = zwordsize-1"
          using right_index by linarith
        have right_sum_below: "?right_index + unsigned n < zwordsize"
          using right_sum by linarith
        have right_shift:
            "testbit (shr x n) ?right_index = testbit x (zwordsize-1)"
          using bits_shr[OF right_range, of x n] right_sum right_sum_below by simp
        have left_at_least_limit: "?limit \<le> ?left_index"
          using False limit_lt_s
          by (cases "i < s"; simp add: sign_index_def; linarith)
        have left_sum_not_below:
            "\<not> ?left_index + unsigned n < zwordsize"
          using left_at_least_limit by linarith
        have left_shift:
            "testbit (shr x n) ?left_index = testbit x (zwordsize-1)"
          using bits_shr[OF left_range, of x n] left_sum_not_below by simp
        show ?thesis
          using left_extension right_extension left_shift right_shift by simp
      qed
    qed
  qed
qed

lemma shl_zero_ext_min:
  assumes "ltu n iwordsize"
  shows "shl (zero_ext s x) n =
    shl (zero_ext (min s (zwordsize - unsigned n)) x) n"
proof -
  have shift_range: "0 \<le> unsigned n" "unsigned n < zwordsize"
    using ltu_iwordsize_inv[OF assms] by auto
  let ?limit = "zwordsize - unsigned n"
  show ?thesis
  proof (cases "s \<le> ?limit")
    case True
    then show ?thesis by (simp add: min_def)
  next
    case False
    have limit_lt_s: "?limit < s" using False by simp
    have min_value: "min s ?limit = ?limit" using False by (simp add: min_def)
    show ?thesis unfolding min_value
    proof (rule same_bits_eq)
      fix i
      assume range: "0 \<le> i" "i < zwordsize"
      have left:
          "testbit (shl (zero_ext s x) n) i =
           (if i < unsigned n then False
            else testbit (zero_ext s x) (i-unsigned n))"
        by (rule bits_shl[OF range])
      have right:
          "testbit (shl (zero_ext ?limit x) n) i =
           (if i < unsigned n then False
            else testbit (zero_ext ?limit x) (i-unsigned n))"
        by (rule bits_shl[OF range])
      show "testbit (shl (zero_ext s x) n) i =
          testbit (shl (zero_ext ?limit x) n) i"
      proof (cases "i < unsigned n")
        case True
        then show ?thesis using left right by simp
      next
        case False
        have source_nonnegative: "0 \<le> i-unsigned n"
          using shift_range False by linarith
        have source_below_limit: "i-unsigned n < ?limit"
          using range by linarith
        have source_below_s: "i-unsigned n < s"
          using source_below_limit limit_lt_s by linarith
        have left_inner:
            "testbit (zero_ext s x) (i-unsigned n) = testbit x (i-unsigned n)"
          using bits_zero_ext[OF source_nonnegative, of s x] source_below_s by simp
        have right_inner:
            "testbit (zero_ext ?limit x) (i-unsigned n) = testbit x (i-unsigned n)"
          using bits_zero_ext[OF source_nonnegative, of ?limit x]
            source_below_limit by simp
        show ?thesis using left right False left_inner right_inner by simp
      qed
    qed
  qed
qed

lemma shl_sign_ext_min:
  assumes "ltu n iwordsize"
  shows "shl (sign_ext s x) n =
    shl (sign_ext (min s (zwordsize - unsigned n)) x) n"
proof -
  have shift_range: "0 \<le> unsigned n" "unsigned n < zwordsize"
    using ltu_iwordsize_inv[OF assms] by auto
  let ?limit = "zwordsize - unsigned n"
  show ?thesis
  proof (cases "s \<le> ?limit")
    case True
    then show ?thesis by (simp add: min_def)
  next
    case False
    have limit_positive: "0 < ?limit" using shift_range by linarith
    have limit_lt_s: "?limit < s" using False by simp
    have min_value: "min s ?limit = ?limit" using False by (simp add: min_def)
    show ?thesis unfolding min_value
    proof (rule same_bits_eq)
      fix i
      assume range: "0 \<le> i" "i < zwordsize"
      have left:
          "testbit (shl (sign_ext s x) n) i =
           (if i < unsigned n then False
            else testbit (sign_ext s x) (i-unsigned n))"
        by (rule bits_shl[OF range])
      have right:
          "testbit (shl (sign_ext ?limit x) n) i =
           (if i < unsigned n then False
            else testbit (sign_ext ?limit x) (i-unsigned n))"
        by (rule bits_shl[OF range])
      show "testbit (shl (sign_ext s x) n) i =
          testbit (shl (sign_ext ?limit x) n) i"
      proof (cases "i < unsigned n")
        case True
        then show ?thesis using left right by simp
      next
        case False
        have source_nonnegative: "0 \<le> i-unsigned n"
          using shift_range False by linarith
        have source_below_word: "i-unsigned n < zwordsize"
          using range shift_range by linarith
        have source_below_limit: "i-unsigned n < ?limit" using range by linarith
        have source_below_s: "i-unsigned n < s"
          using source_below_limit limit_lt_s by linarith
        have left_inner:
            "testbit (sign_ext s x) (i-unsigned n) = testbit x (i-unsigned n)"
          using bits_sign_ext[OF source_nonnegative source_below_word, of s x]
            source_below_s by simp
        have right_inner:
            "testbit (sign_ext ?limit x) (i-unsigned n) = testbit x (i-unsigned n)"
          using bits_sign_ext[OF source_nonnegative source_below_word, of ?limit x]
            source_below_limit by simp
        show ?thesis using left right False left_inner right_inner by simp
      qed
    qed
  qed
qed

lemma one_bits_range:
  assumes "i \<in> set (one_bits x)"
  shows "ltu i iwordsize"
proof -
  obtain raw where raw_member:
      "raw \<in> set (Z_one_bits wordsize (unsigned x) 0)"
    and i_def: "i = repr raw"
    using assms unfolding one_bits_def by auto
  have raw_range: "0 \<le> raw \<and> raw < zwordsize"
    using Zbits.Z_one_bits_range[OF raw_member]
    by (simp add: zwordsize_def)
  have zwordsize_below_modulus: "zwordsize < modulus"
    using wordsize_pos by (simp add: zwordsize_def modulus_def)
  have raw_max: "raw \<le> max_unsigned"
    using raw_range zwordsize_below_modulus
    by (simp add: max_unsigned_def; linarith)
  have raw_unsigned: "unsigned i = raw"
    using i_def unsigned_repr[of raw] raw_range raw_max by simp
  show ?thesis using raw_range raw_unsigned unsigned_repr_wordsize
    by (simp add: ltu_def)
qed

fun int_of_one_bits :: "'w Make.int list \<Rightarrow> 'w Make.int" where
  "int_of_one_bits [] = zero"
| "int_of_one_bits (a # rest) =
    add (shl one a) (int_of_one_bits rest)"

lemma int_of_one_bits_map:
  assumes range: "\<And>i. i \<in> set raw \<Longrightarrow> 0 \<le> i \<and> i < zwordsize"
  shows "int_of_one_bits (map (repr :: int \<Rightarrow> 'w Make.int) raw) =
    repr (powerserie raw)"
  using range
proof (induction raw)
  case Nil
  then show ?case by (simp add: zero_def)
next
  case (Cons a rest)
  have a_range: "0 \<le> a \<and> a < zwordsize"
    by (rule Cons.prems) simp
  have rest_range: "\<And>i. i \<in> set rest \<Longrightarrow> 0 \<le> i \<and> i < zwordsize"
    by (rule Cons.prems) simp
  have ih:
      "int_of_one_bits (map (repr :: int \<Rightarrow> 'w Make.int) rest) =
       repr (powerserie rest)"
    by (rule Cons.IH[OF rest_range])
  have zwordsize_below_modulus: "zwordsize < modulus"
    using wordsize_pos by (simp add: zwordsize_def modulus_def)
  have a_max: "a \<le> max_unsigned"
    using a_range zwordsize_below_modulus
    by (simp add: max_unsigned_def; linarith)
  have unsigned_a: "unsigned (repr a :: 'w Make.int) = a"
    by (rule unsigned_repr) (use a_range a_max in simp)+
  have shifted:
      "shl (one :: 'w Make.int) (repr a :: 'w Make.int) = repr (two_p a)"
    using shl_one_two_p[of "repr a :: 'w Make.int"] unsigned_a by simp
  have left_related:
      "eqm (unsigned (repr (two_p a) :: 'w Make.int)) (two_p a)"
    by (rule eqm_sym, rule eqm_unsigned_repr)
  have right_related:
      "eqm (unsigned (repr (powerserie rest) :: 'w Make.int))
        (powerserie rest)"
    by (rule eqm_sym, rule eqm_unsigned_repr)
  have sum_related:
      "eqm
        (unsigned (repr (two_p a) :: 'w Make.int) +
         unsigned (repr (powerserie rest) :: 'w Make.int))
        (two_p a + powerserie rest)"
    by (rule eqm_add[OF left_related right_related])
  have addition:
      "add (repr (two_p a) :: 'w Make.int) (repr (powerserie rest)) =
       repr (two_p a + powerserie rest)"
    unfolding add_def by (rule eqm_samerepr[OF sum_related])
  show ?case using ih shifted addition by simp
qed

lemma one_bits_decomp:
  "x = int_of_one_bits (one_bits x)"
proof -
  let ?raw = "Z_one_bits wordsize (unsigned x) 0"
  have unsigned_power_range:
      "0 \<le> unsigned x \<and> unsigned x < two_power_nat wordsize"
    using unsigned_range[of x]
    by (simp add: modulus_def two_power_nat_def)
  have unsigned_nonnegative: "0 \<le> unsigned x"
    using unsigned_power_range by simp
  have unsigned_below: "unsigned x < two_power_nat wordsize"
    using unsigned_power_range by simp
  have raw_range:
      "\<And>i. i \<in> set ?raw \<Longrightarrow> 0 \<le> i \<and> i < zwordsize"
  proof -
    fix i
    assume member: "i \<in> set ?raw"
    show "0 \<le> i \<and> i < zwordsize"
      using Zbits.Z_one_bits_range[OF member]
      by (simp add: zwordsize_def)
  qed
  have power_sum: "unsigned x = powerserie ?raw"
    by (rule Zbits.Z_one_bits_powerserie[OF unsigned_nonnegative unsigned_below])
  have reconstructed:
      "int_of_one_bits (map (repr :: int \<Rightarrow> 'w Make.int) ?raw) =
       repr (powerserie ?raw)"
    by (rule int_of_one_bits_map[OF raw_range])
  have original: "repr (unsigned x) = x" by (rule repr_unsigned)
  show ?thesis unfolding one_bits_def
    using reconstructed power_sum original by simp
qed

lemma negate_cmp: "cmp (negate_comparison c) x y = (\<not> cmp c x y)"
  by (cases c; simp)

lemma negate_cmpu: "cmpu (negate_comparison c) x y = (\<not> cmpu c x y)"
  by (cases c; simp)

lemma swap_cmp: "cmp (swap_comparison c) x y = cmp c y x"
  by (cases c; simp add: eq_sym)

lemma swap_cmpu: "cmpu (swap_comparison c) x y = cmpu c y x"
  by (cases c; simp add: eq_sym)

lemma eq_iff: "eq x y \<longleftrightarrow> x = y"
  by (simp add: eq_def word_uint_eq_iff unsigned_def intval_def)

lemma add_right_cancel_iff:
  "add x d = add y d \<longleftrightarrow> x = y"
proof
  assume equal: "add x d = add y d"
  have recover_x: "add (add x d) (neg d) = x"
  proof -
    have "add (add x d) (neg d) = add x (add d (neg d))"
      by (rule add_assoc)
    also have "... = x" by (simp add: add_neg_zero add_zero)
    finally show ?thesis .
  qed
  have recover_y: "add (add y d) (neg d) = y"
  proof -
    have "add (add y d) (neg d) = add y (add d (neg d))"
      by (rule add_assoc)
    also have "... = y" by (simp add: add_neg_zero add_zero)
    finally show ?thesis .
  qed
  have transformed:
      "add (add x d) (neg d) = add (add y d) (neg d)"
    by (rule arg_cong[OF equal])
  have "x = add (add x d) (neg d)" by (rule sym, rule recover_x)
  also have "... = add (add y d) (neg d)" by (rule transformed)
  also have "... = y" by (rule recover_y)
  finally show "x = y" .
next
  assume "x = y"
  then show "add x d = add y d" by simp
qed

lemma translate_eq:
  "eq (add x d) (add y d) = eq x y"
  by (simp add: eq_iff add_right_cancel_iff)

lemma translate_ltu:
  assumes "0 \<le> unsigned x + unsigned d"
    "unsigned x + unsigned d \<le> max_unsigned"
    "0 \<le> unsigned y + unsigned d"
    "unsigned y + unsigned d \<le> max_unsigned"
  shows "ltu (add x d) (add y d) = ltu x y"
proof -
  have x_value: "unsigned (add x d) = unsigned x + unsigned d"
    unfolding add_def by (rule unsigned_repr[OF assms(1,2)])
  have y_value: "unsigned (add y d) = unsigned y + unsigned d"
    unfolding add_def by (rule unsigned_repr[OF assms(3,4)])
  show ?thesis using x_value y_value by (simp add: ltu_def)
qed

lemma translate_cmpu:
  assumes x_range:
      "0 \<le> unsigned x + unsigned d"
      "unsigned x + unsigned d \<le> max_unsigned"
    and y_range:
      "0 \<le> unsigned y + unsigned d"
      "unsigned y + unsigned d \<le> max_unsigned"
  shows "cmpu c (add x d) (add y d) = cmpu c x y"
  using translate_eq[of x d y]
    translate_ltu[OF x_range y_range]
    translate_ltu[OF y_range x_range]
  by (cases c; simp)

lemma translate_lt:
  assumes "min_signed \<le> signed x + signed d"
    "signed x + signed d \<le> max_signed"
    "min_signed \<le> signed y + signed d"
    "signed y + signed d \<le> max_signed"
  shows "lt (add x d) (add y d) = lt x y"
proof -
  have x_value: "signed (add x d) = signed x + signed d"
    using add_signed[of x d] signed_repr[OF assms(1,2)] by simp
  have y_value: "signed (add y d) = signed y + signed d"
    using add_signed[of y d] signed_repr[OF assms(3,4)] by simp
  show ?thesis using x_value y_value by (simp add: lt_def)
qed

lemma translate_cmp:
  assumes x_range:
      "min_signed \<le> signed x + signed d"
      "signed x + signed d \<le> max_signed"
    and y_range:
      "min_signed \<le> signed y + signed d"
      "signed y + signed d \<le> max_signed"
  shows "cmp c (add x d) (add y d) = cmp c x y"
  using translate_eq[of x d y]
    translate_lt[OF x_range y_range]
    translate_lt[OF y_range x_range]
  by (cases c; simp)

lemma notbool_isfalse_istrue:
  "is_false x \<Longrightarrow> is_true (notbool x)"
  by (simp add: is_false_def is_true_def notbool_def eq_true one_not_zero)

lemma notbool_istrue_isfalse:
  "is_true x \<Longrightarrow> is_false (notbool x)"
  by (simp add: is_false_def is_true_def notbool_def eq_def
    word_uint_eq_iff unsigned_def intval_def)

lemma ltu_range_test:
  assumes "ltu x y" "unsigned y \<le> max_signed"
  shows "0 \<le> signed x \<and> signed x < unsigned y"
proof -
  have unsigned_order: "0 \<le> unsigned x \<and> unsigned x < unsigned y"
    by (rule ltu_inv[OF assms(1)])
  have x_below_signed: "unsigned x \<le> max_signed"
    using unsigned_order assms by linarith
  have signed_value: "signed x = unsigned x"
    by (rule signed_eq_unsigned[OF x_below_signed])
  show ?thesis using unsigned_order signed_value by simp
qed

theorem lt_sub_overflow:
  "xor (sub_overflow x y zero) (negative (sub x y)) =
    (if lt x y then one else zero)"
proof -
  let ?X = "signed x"
  let ?Y = "signed y"
  let ?D = "?X-?Y"
  have x_range: "min_signed \<le> ?X" "?X \<le> max_signed"
    using signed_range[of x] by auto
  have y_range: "min_signed \<le> ?Y" "?Y \<le> max_signed"
    using signed_range[of y] by auto
  have difference_lower: "-modulus < ?D"
    using x_range(1) y_range(2) half_modulus_modulus
    unfolding min_signed_def max_signed_def by linarith
  have difference_upper: "?D < modulus"
    using x_range(2) y_range(1) half_modulus_modulus
    unfolding min_signed_def max_signed_def by linarith
  have sub_word: "sub x y = repr ?D" by (rule sub_signed)
  show ?thesis
  proof (cases "0 \<le> ?D")
    case True
    have difference_nonnegative: "0 \<le> ?D" using True .
    have comparison_false: "\<not> lt x y"
      using True by (simp add: lt_def)
    show ?thesis
    proof (cases "?D \<le> max_signed")
      case True
      have lower: "min_signed \<le> ?D"
        using difference_nonnegative min_signed_neg by linarith
      have signed_result: "signed (repr ?D) = ?D"
        by (rule signed_repr[OF lower True])
      have result_not_negative: "\<not> lt (repr ?D) zero"
        using signed_result difference_nonnegative by (simp add: lt_def signed_zero)
      show ?thesis
        using difference_nonnegative True lower comparison_false signed_result sub_word
          result_not_negative
        by (simp add: sub_overflow_def negative_def signed_zero xor_zero)
    next
      case False
      have lower: "min_signed \<le> ?D"
        using difference_nonnegative min_signed_neg by linarith
      have d_mod: "?D mod modulus = ?D"
        by (rule mod_pos_pos_trivial[OF difference_nonnegative difference_upper])
      have not_below_half: "\<not> ?D < half_modulus"
        using False by (simp add: max_signed_def)
      have signed_result: "signed (repr ?D) = ?D-modulus"
        using signed_repr_eq[of ?D] d_mod not_below_half by simp
      have wrapped_negative: "?D-modulus < 0" using difference_upper by linarith
      have result_negative: "lt (repr ?D) zero"
        using signed_result wrapped_negative by (simp add: lt_def signed_zero)
      show ?thesis
        using difference_nonnegative False lower comparison_false signed_result
          wrapped_negative result_negative sub_word
        by (simp add: sub_overflow_def negative_def signed_zero xor_one_one)
    qed
  next
    case False
    have difference_negative: "?D < 0" using False by simp
    have comparison_true: "lt x y"
      using difference_negative by (simp add: lt_def)
    show ?thesis
    proof (cases "min_signed \<le> ?D")
      case True
      have upper: "?D \<le> max_signed"
        using difference_negative max_signed_def half_modulus_pos by linarith
      have signed_result: "signed (repr ?D) = ?D"
        by (rule signed_repr[OF True upper])
      have result_negative: "lt (repr ?D) zero"
        using signed_result difference_negative by (simp add: lt_def signed_zero)
      show ?thesis
        using True upper difference_negative comparison_true signed_result
          result_negative sub_word
        by (simp add: sub_overflow_def negative_def signed_zero xor_zero_one)
    next
      case False
      have shifted_nonnegative: "0 \<le> ?D+modulus"
        using difference_lower by linarith
      have shifted_below: "?D+modulus < modulus"
        using difference_negative by linarith
      have d_mod: "?D mod modulus = ?D+modulus"
      proof -
        have shifted_mod: "(?D+modulus) mod modulus = ?D+modulus"
          by (rule mod_pos_pos_trivial[OF shifted_nonnegative shifted_below])
        show ?thesis using shifted_mod by simp
      qed
      have below_half: "?D+modulus < half_modulus"
        using False half_modulus_modulus
        by (simp add: min_signed_def; linarith)
      have signed_result: "signed (repr ?D) = ?D+modulus"
        using signed_repr_eq[of ?D] d_mod below_half by simp
      have wrapped_nonnegative: "0 \<le> ?D+modulus"
        by (rule shifted_nonnegative)
      have result_not_negative: "\<not> lt (repr ?D) zero"
        using signed_result wrapped_nonnegative by (simp add: lt_def signed_zero)
      show ?thesis
        using False difference_negative comparison_true signed_result
          wrapped_nonnegative result_not_negative sub_word
        by (simp add: sub_overflow_def negative_def signed_zero xor_zero)
    qed
  qed
qed

lemma signed_eq: "eq x y \<longleftrightarrow> signed x = signed y"
  by (rule eq_signed)

lemma not_lt: "(\<not> lt y x) \<longleftrightarrow> (lt x y \<or> eq x y)"
  by (simp add: lt_def signed_eq; linarith)

lemma lt_not: "lt y x \<longleftrightarrow> (\<not> lt x y \<and> \<not> eq x y)"
  by (simp add: lt_def signed_eq; linarith)

lemma not_ltu: "(\<not> ltu y x) \<longleftrightarrow> (ltu x y \<or> eq x y)"
  by (simp add: ltu_def eq_def word_uint_eq_iff unsigned_def intval_def; linarith)

lemma ltu_not: "ltu y x \<longleftrightarrow> (\<not> ltu x y \<and> \<not> eq x y)"
  by (simp add: ltu_def eq_def word_uint_eq_iff unsigned_def intval_def; linarith)

definition no_overlap ::
    "'w Make.int \<Rightarrow> int \<Rightarrow> 'w Make.int \<Rightarrow> int \<Rightarrow> bool" where
  "no_overlap offset1 size1 offset2 size2 \<longleftrightarrow>
    unsigned offset1 + size1 < modulus \<and>
    unsigned offset2 + size2 < modulus \<and>
    (unsigned offset1 + size1 \<le> unsigned offset2 \<or>
     unsigned offset2 + size2 \<le> unsigned offset1)"

lemma no_overlap_sound:
  assumes size1_positive: "0 < size1"
    and size2_positive: "0 < size2"
    and separated: "no_overlap offset1 size1 offset2 size2"
  shows "unsigned (add base offset1) + size1 \<le> unsigned (add base offset2) \<or>
    unsigned (add base offset2) + size2 \<le> unsigned (add base offset1)"
proof -
  from separated have first_below: "unsigned offset1 + size1 < modulus"
    and second_below: "unsigned offset2 + size2 < modulus"
    and source_order:
      "unsigned offset1 + size1 \<le> unsigned offset2 \<or>
       unsigned offset2 + size2 \<le> unsigned offset1"
    by (simp_all add: no_overlap_def)
  have offset1_range: "0 \<le> unsigned offset1" "unsigned offset1 < modulus"
    using unsigned_range[of offset1] by auto
  have offset2_range: "0 \<le> unsigned offset2" "unsigned offset2 < modulus"
    using unsigned_range[of offset2] by auto
  from unsigned_add_either[of base offset1]
  consider
      (first_plain) "unsigned (add base offset1) = unsigned base + unsigned offset1"
    | (first_wrapped) "unsigned (add base offset1) = unsigned base + unsigned offset1 - modulus"
    by blast
  then show ?thesis
  proof cases
    case first_plain
    from unsigned_add_either[of base offset2]
    consider
        (second_plain) "unsigned (add base offset2) = unsigned base + unsigned offset2"
      | (second_wrapped) "unsigned (add base offset2) = unsigned base + unsigned offset2 - modulus"
      by blast
    then show ?thesis
    proof cases
      case second_plain
      show ?thesis using source_order first_plain second_plain by linarith
    next
      case second_wrapped
      show ?thesis using source_order first_plain second_wrapped first_below
        second_below offset1_range offset2_range size1_positive size2_positive
        unsigned_range[of base] by linarith
    qed
  next
    case first_wrapped
    from unsigned_add_either[of base offset2]
    consider
        (second_plain) "unsigned (add base offset2) = unsigned base + unsigned offset2"
      | (second_wrapped) "unsigned (add base offset2) = unsigned base + unsigned offset2 - modulus"
      by blast
    then show ?thesis
    proof cases
      case second_plain
      show ?thesis using source_order first_wrapped second_plain first_below
        second_below offset1_range offset2_range size1_positive size2_positive
        unsigned_range[of base] by linarith
    next
      case second_wrapped
      show ?thesis using source_order first_wrapped second_wrapped by linarith
    qed
  qed
qed

definition size :: "'w Make.int \<Rightarrow> int" where
  "size x = Zsize (unsigned x)"

lemma size_zero: "size zero = 0"
  by (simp add: size_def unsigned_zero Zsize_def)

lemma bits_size_1:
  "x = zero \<or> testbit x (size x - 1)"
proof (cases "unsigned x = 0")
  case True
  have "repr (unsigned x) = repr 0" using True by simp
  then have "x = zero" by (simp add: repr_unsigned zero_def)
  then show ?thesis by simp
next
  case False
  have positive: "0 < unsigned x" using unsigned_range[of x] False by linarith
  have "Ztestbit (unsigned x) (Zsize (unsigned x)-1)"
    by (rule Zbits.Ztestbit_size_1[OF positive])
  then show ?thesis by (simp add: size_def testbit_def)
qed

lemma bits_size_2:
  assumes "size x \<le> i"
  shows "\<not> testbit x i"
proof -
  have nonnegative: "0 \<le> unsigned x" using unsigned_range[of x] by simp
  have above: "Zsize (unsigned x) \<le> i" using assms by (simp add: size_def)
  show ?thesis unfolding testbit_def
    by (rule Zbits.Ztestbit_size_2[OF nonnegative above])
qed

lemma size_range: "0 \<le> size x \<and> size x \<le> zwordsize"
proof -
  have nonnegative: "0 \<le> unsigned x" using unsigned_range[of x] by simp
  have upper: "unsigned x < two_p zwordsize"
    using unsigned_range[of x]
    by (simp add: modulus_def zwordsize_def two_p_def)
  have size_upper: "Zsize (unsigned x) \<le> zwordsize"
    by (rule Zbits.Zsize_interval_2[OF _ nonnegative upper])
      (simp add: zwordsize_def)
  have size_nonnegative: "0 \<le> Zsize (unsigned x)"
    using nonnegative by (simp add: Zsize_def)
  show ?thesis using size_upper size_nonnegative by (simp add: size_def)
qed

lemma bits_size_3:
  assumes n_nonnegative: "0 \<le> n"
    and high_zero:
      "\<And>i. n \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow> \<not> testbit x i"
  shows "size x \<le> n"
proof (rule ccontr)
  assume "\<not> size x \<le> n"
  then have below_size: "n < size x" by simp
  from bits_size_1[of x] show False
  proof
    assume "x = zero"
    then show False using below_size n_nonnegative by (simp add: size_zero)
  next
    assume top_bit: "testbit x (size x - 1)"
    have index_low: "n \<le> size x - 1" using below_size by linarith
    have index_high: "size x - 1 < zwordsize"
      using size_range[of x] by linarith
    have "\<not> testbit x (size x - 1)"
      by (rule high_zero[OF index_low index_high])
    then show False using top_bit by blast
  qed
qed

lemma bits_size_4:
  assumes n_nonnegative: "0 \<le> n"
    and top_bit: "testbit x (n-1)"
    and high_zero:
      "\<And>i. n \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow> \<not> testbit x i"
  shows "size x = n"
proof -
  have upper: "size x \<le> n" by (rule bits_size_3[OF n_nonnegative high_zero])
  have lower: "n \<le> size x"
  proof (rule ccontr)
    assume "\<not> n \<le> size x"
    then have "size x \<le> n-1" by linarith
    then have "\<not> testbit x (n-1)" by (rule bits_size_2)
    then show False using top_bit by blast
  qed
  show ?thesis using upper lower by simp
qed

lemma size_interval_1:
  "0 \<le> unsigned x \<and> unsigned x < two_p (size x)"
  unfolding size_def by (rule Zbits.Zsize_interval_1)
    (use unsigned_range[of x] in simp)

lemma size_interval_2:
  assumes "0 \<le> n" "0 \<le> unsigned x" "unsigned x < two_p n"
  shows "size x \<le> n"
  unfolding size_def by (rule Zbits.Zsize_interval_2[OF assms])

lemma size_and: "size (and a b) \<le> min (size a) (size b)"
proof (rule bits_size_3)
  show "0 \<le> min (size a) (size b)"
    using size_range[of a] size_range[of b] by simp
next
  fix i
  assume lower: "min (size a) (size b) \<le> i"
    and upper: "i < zwordsize"
  have min_nonnegative: "0 \<le> min (size a) (size b)"
    using size_range[of a] size_range[of b] by simp
  have i_nonnegative: "0 \<le> i" using min_nonnegative lower by linarith
  have bit_formula:
      "testbit (and a b) i = (testbit a i \<and> testbit b i)"
    by (rule bits_and[OF i_nonnegative upper])
  show "\<not> testbit (and a b) i"
  proof (cases "size a \<le> size b")
    case True
    have "size a \<le> i" using lower True by simp
    then have "\<not> testbit a i" by (rule bits_size_2)
    then show ?thesis using bit_formula by blast
  next
    case False
    have "size b \<le> i" using lower False by simp
    then have "\<not> testbit b i" by (rule bits_size_2)
    then show ?thesis using bit_formula by blast
  qed
qed

lemma and_interval:
  "0 \<le> unsigned (and a b) \<and>
   unsigned (and a b) < two_p (min (size a) (size b))"
proof -
  note base = size_interval_1[of "and a b"]
  have nonnegative: "0 \<le> size (and a b)" using size_range by simp
  have power_le:
      "two_p (size (and a b)) \<le> two_p (min (size a) (size b))"
    by (rule two_p_monotone[OF nonnegative size_and])
  show ?thesis using base power_le by linarith
qed

lemma size_positive:
  assumes "x \<noteq> zero"
  shows "0 < size x"
proof -
  from bits_size_1[of x] have top_bit: "testbit x (size x-1)"
    using assms by blast
  have nonnegative: "0 \<le> size x" using size_range[of x] by simp
  show ?thesis
  proof (rule ccontr)
    assume "\<not> 0 < size x"
    then have zero_size: "size x = 0" using nonnegative by simp
    have "\<not> testbit x (size x-1)"
      by (rule bits_below) (simp add: zero_size)
    then show False using top_bit by blast
  qed
qed

lemma size_or: "size (or a b) = max (size a) (size b)"
proof (cases "a = zero")
  case True
  have b_nonnegative: "0 \<le> size b" using size_range[of b] by simp
  have "or a b = b"
    using True or_commut[of a b] or_zero[of b] by simp
  then show ?thesis using True b_nonnegative by (simp add: size_zero max_def)
next
  case a_nonzero: False
  show ?thesis
  proof (cases "b = zero")
    case True
    have a_nonnegative: "0 \<le> size a" using size_range[of a] by simp
    then show ?thesis using True by (simp add: size_zero or_zero max_def)
  next
    case b_nonzero: False
    have a_positive: "0 < size a" by (rule size_positive[OF a_nonzero])
    have b_positive: "0 < size b" by (rule size_positive[OF b_nonzero])
    show ?thesis
    proof (cases "size a \<le> size b")
      case True
      have target_max: "max (size a) (size b) = size b"
        using True by (simp add: max_def)
      have b_top: "testbit b (size b-1)" using bits_size_1[of b] b_nonzero by blast
      have top_nonnegative: "0 \<le> size b-1" using b_positive by linarith
      have top_below: "size b-1 < zwordsize" using size_range[of b] by linarith
      have result_top: "testbit (or a b) (size b-1)"
        using bits_or[OF top_nonnegative top_below, of a b] b_top by simp
      have high_zero:
          "\<And>i. size b \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
            \<not> testbit (or a b) i"
      proof -
        fix i
        assume lower: "size b \<le> i" and upper: "i < zwordsize"
        have i_nonnegative: "0 \<le> i" using b_positive lower by linarith
        have a_zero: "\<not> testbit a i"
          by (rule bits_size_2) (use True lower in linarith)
        have b_zero: "\<not> testbit b i" by (rule bits_size_2[OF lower])
        show "\<not> testbit (or a b) i"
          using bits_or[OF i_nonnegative upper, of a b] a_zero b_zero by simp
      qed
      have "size (or a b) = size b"
        by (rule bits_size_4[OF _ result_top high_zero]) (use b_positive in simp)
      then show ?thesis using target_max by simp
    next
      case False
      have order: "size b \<le> size a" using False by simp
      have target_max: "max (size a) (size b) = size a"
        using order by (simp add: max_def)
      have a_top: "testbit a (size a-1)" using bits_size_1[of a] a_nonzero by blast
      have top_nonnegative: "0 \<le> size a-1" using a_positive by linarith
      have top_below: "size a-1 < zwordsize" using size_range[of a] by linarith
      have result_top: "testbit (or a b) (size a-1)"
        using bits_or[OF top_nonnegative top_below, of a b] a_top by simp
      have high_zero:
          "\<And>i. size a \<le> i \<Longrightarrow> i < zwordsize \<Longrightarrow>
            \<not> testbit (or a b) i"
      proof -
        fix i
        assume lower: "size a \<le> i" and upper: "i < zwordsize"
        have i_nonnegative: "0 \<le> i" using a_positive lower by linarith
        have a_zero: "\<not> testbit a i" by (rule bits_size_2[OF lower])
        have b_zero: "\<not> testbit b i"
          by (rule bits_size_2) (use order lower in linarith)
        show "\<not> testbit (or a b) i"
          using bits_or[OF i_nonnegative upper, of a b] a_zero b_zero by simp
      qed
      have "size (or a b) = size a"
        by (rule bits_size_4[OF _ result_top high_zero]) (use a_positive in simp)
      then show ?thesis using target_max by simp
    qed
  qed
qed

lemma or_interval:
  "0 \<le> unsigned (or a b) \<and>
   unsigned (or a b) < two_p (max (size a) (size b))"
  using size_interval_1[of "or a b"] size_or[of a b] by simp

lemma size_xor: "size (xor a b) \<le> max (size a) (size b)"
proof (rule bits_size_3)
  have size_a_nonnegative: "0 \<le> size a" using size_range[of a] by simp
  show "0 \<le> max (size a) (size b)"
    by (rule order_trans[OF size_a_nonnegative max.cobounded1])
next
  fix i
  assume lower: "max (size a) (size b) \<le> i"
    and upper: "i < zwordsize"
  have size_a_nonnegative: "0 \<le> size a" using size_range[of a] by simp
  have max_nonnegative: "0 \<le> max (size a) (size b)"
    by (rule order_trans[OF size_a_nonnegative max.cobounded1])
  have i_nonnegative: "0 \<le> i" using max_nonnegative lower by linarith
  have a_zero: "\<not> testbit a i"
    by (rule bits_size_2) (use lower in simp)
  have b_zero: "\<not> testbit b i"
    by (rule bits_size_2) (use lower in simp)
  have formula:
      "testbit (xor a b) i = (testbit a i \<noteq> testbit b i)"
    by (rule bits_xor[OF i_nonnegative upper])
  show "\<not> testbit (xor a b) i" using formula a_zero b_zero by blast
qed

lemma xor_interval:
  "0 \<le> unsigned (xor a b) \<and>
   unsigned (xor a b) < two_p (max (size a) (size b))"
proof -
  note base = size_interval_1[of "xor a b"]
  have nonnegative: "0 \<le> size (xor a b)" using size_range by simp
  have power_le:
      "two_p (size (xor a b)) \<le> two_p (max (size a) (size b))"
    by (rule two_p_monotone[OF nonnegative size_xor])
  show ?thesis using base power_le by linarith
qed

end


locale Wordsize_32
begin
definition wordsize :: nat where "wordsize = 32"
lemma wordsize_not_zero: "wordsize \<noteq> 0"
  by (simp add: wordsize_def)
end

global_interpretation Int: Make 32 "TYPE(32)"
  by unfold_locales simp_all

lemma int_wordsize_divides_modulus:
  "Int.zwordsize dvd Int.modulus"
  unfolding Int.zwordsize_def Int.modulus_def
  by (rule dvdI[where k=134217728]) simp

locale Wordsize_8
begin
definition wordsize :: nat where "wordsize = 8"
lemma wordsize_not_zero: "wordsize \<noteq> 0"
  by (simp add: wordsize_def)
end

global_interpretation Byte: Make 8 "TYPE(8)"
  by unfold_locales simp_all

locale Wordsize_64
begin
definition wordsize :: nat where "wordsize = 64"
lemma wordsize_not_zero: "wordsize \<noteq> 0"
  by (simp add: wordsize_def)
end

global_interpretation Int64: Make 64 "TYPE(64)"
  by unfold_locales simp_all

locale Int64
begin

lemma modulus_val: "Int64.modulus = 18446744073709551616"
  by (simp add: Int64.modulus_def)

lemma half_modulus_val: "Int64.half_modulus = 9223372036854775808"
  by (simp add: Int64.half_modulus_def modulus_val)

lemma max_unsigned_val: "Int64.max_unsigned = 18446744073709551615"
  by (simp add: Int64.max_unsigned_def modulus_val)

lemma max_signed_val: "Int64.max_signed = 9223372036854775807"
  by (simp add: Int64.max_signed_def half_modulus_val)

lemma min_signed_val: "Int64.min_signed = -9223372036854775808"
  by (simp add: Int64.min_signed_def half_modulus_val)

type_synonym compcert_int32 = "32 word"
type_synonym compcert_int64 = "64 word"

definition iwordsize' :: compcert_int32 where
  "iwordsize' = Int.repr 64"

definition shl' :: "compcert_int64 \<Rightarrow> compcert_int32 \<Rightarrow> compcert_int64" where
  "shl' x y = Int64.repr
    (push_bit (nat (Make.unsigned y)) (Make.unsigned x))"

definition shru' :: "compcert_int64 \<Rightarrow> compcert_int32 \<Rightarrow> compcert_int64" where
  "shru' x y = Int64.repr
    (drop_bit (nat (Make.unsigned y)) (Make.unsigned x))"

definition shr' :: "compcert_int64 \<Rightarrow> compcert_int32 \<Rightarrow> compcert_int64" where
  "shr' x y = Int64.repr
    (drop_bit (nat (Make.unsigned y)) (Make.signed 64 x))"

definition rol' :: "compcert_int64 \<Rightarrow> compcert_int32 \<Rightarrow> compcert_int64" where
  "rol' x y = Make.rol 64 x (Int64.repr (Make.unsigned y))"

definition shrx' :: "compcert_int64 \<Rightarrow> compcert_int32 \<Rightarrow> compcert_int64" where
  "shrx' x y = Make.divs 64 x (shl' Int64.one y)"

definition wide_shift :: "compcert_int32 \<Rightarrow> compcert_int64" where
  "wide_shift y = Int64.repr (Make.unsigned y)"

lemma wide_shift_unsigned:
  "Make.unsigned (wide_shift y) = Make.unsigned y"
proof -
  have source_range:
      "0 \<le> Make.unsigned y \<and> Make.unsigned y < Int.modulus"
    by (rule Int.unsigned_range)
  have source_upper: "Make.unsigned y \<le> Int64.max_unsigned"
    using source_range
    by (simp add: Int.modulus_def Int64.max_unsigned_def Int64.modulus_def; linarith)
  show ?thesis unfolding wide_shift_def
    by (rule Int64.unsigned_repr) (use source_range source_upper in simp)+
qed

lemma wide_shift_zero:
  "wide_shift Int.zero = Int64.zero"
  by (simp add: wide_shift_def Int.unsigned_zero Int64.zero_def)

lemma shl'_as_shl:
  "shl' x y = Int64.shl x (wide_shift y)"
  unfolding shl'_def Int64.shl_def using wide_shift_unsigned[of y] by simp

lemma shru'_as_shru:
  "shru' x y = Int64.shru x (wide_shift y)"
  unfolding shru'_def Int64.shru_def using wide_shift_unsigned[of y] by simp

lemma shr'_as_shr:
  "shr' x y = Make.shr 64 x (wide_shift y)"
  unfolding shr'_def Int64.shr_def using wide_shift_unsigned[of y] by simp

lemma shrx'_as_shrx:
  "shrx' x y = Make.shrx 64 x (wide_shift y)"
  unfolding shrx'_def Int64.shrx_def using shl'_as_shl[of Int64.one y] by simp

lemma iwordsize'_unsigned: "Make.unsigned iwordsize' = 64"
  by (simp add: iwordsize'_def Int.unsigned_repr_eq Int.modulus_def)

lemma wide_shift_ltu_iwordsize:
  assumes "Int.ltu n iwordsize'"
  shows "Int64.ltu (wide_shift n) Int64.iwordsize"
proof -
  have source_less: "Make.unsigned n < 64"
    using assms iwordsize'_unsigned by (simp add: Int.ltu_def)
  have target_limit: "Make.unsigned Int64.iwordsize = 64"
    using Int64.unsigned_repr_wordsize by (simp add: Int64.zwordsize_def)
  show ?thesis using source_less wide_shift_unsigned[of n] target_limit
    by (simp add: Int64.ltu_def)
qed

definition shr_carry' :: "compcert_int64 \<Rightarrow> compcert_int32 \<Rightarrow> compcert_int64" where
  "shr_carry' x y =
    (if Make.lt 64 x Int64.zero \<and>
         \<not> Int64.eq
           (Int64.and x (Int64.sub (shl' Int64.one y) Int64.one)) Int64.zero
     then Int64.one else Int64.zero)"

lemma bits_shl':
  assumes range: "0 \<le> i" "i < 64"
  shows "Make.testbit (shl' x y) i =
    (if i < Make.unsigned y then False
     else Make.testbit x (i-Make.unsigned y))"
proof -
  have int64_range: "i < Int64.zwordsize"
    using range by (simp add: Int64.zwordsize_def)
  have repr_bit:
      "Make.testbit (Int64.repr
        (push_bit (nat (Make.unsigned y)) (Make.unsigned x)) :: compcert_int64) i =
       Ztestbit (push_bit (nat (Make.unsigned y)) (Make.unsigned x)) i"
    by (rule Int64.testbit_repr[OF range(1) int64_range])
  show ?thesis
  proof (cases "i < Make.unsigned y")
  case True
  have nat_less: "nat i < nat (Make.unsigned y)"
    using range Int.unsigned_range[of y] True by simp
  show ?thesis unfolding shl'_def
    using repr_bit range True nat_less
    by (simp add: Int64.testbit_def Ztestbit_def bit_push_bit_iff_int)
next
  case False
  have shift_nonnegative: "0 \<le> Make.unsigned y"
    using Int.unsigned_range[of y] by simp
  have nat_le: "nat (Make.unsigned y) \<le> nat i"
    using range shift_nonnegative False by simp
  have nat_diff: "nat (i-Make.unsigned y) = nat i - nat (Make.unsigned y)"
    using range shift_nonnegative False by simp
  have shifted_nonnegative: "0 \<le> i-Make.unsigned y"
    using False by simp
  have source_bit:
      "Make.testbit x (i-Make.unsigned y) =
       Ztestbit (Make.unsigned x) (i-Make.unsigned y)"
    by (simp add: Int64.testbit_def)
  show ?thesis unfolding shl'_def
    using repr_bit range False nat_le nat_diff shifted_nonnegative source_bit
    by (simp add: Int64.testbit_def Ztestbit_def bit_push_bit_iff_int)
  qed
qed

lemma bits_shru':
  assumes range: "0 \<le> i" "i < 64"
  shows "Make.testbit (shru' x y) i =
    (if i + Make.unsigned y < 64
     then Make.testbit x (i+Make.unsigned y) else False)"
proof -
  have shift_nonnegative: "0 \<le> Make.unsigned y"
    using Int.unsigned_range[of y] by simp
  have nat_add: "nat (i+Make.unsigned y) = nat i + nat (Make.unsigned y)"
    using range shift_nonnegative by simp
  have raw:
      "Ztestbit (drop_bit (nat (Make.unsigned y)) (Make.unsigned x)) i =
       Ztestbit (Make.unsigned x) (i+Make.unsigned y)"
    using range shift_nonnegative nat_add
    by (simp add: Ztestbit_def bit_drop_bit_eq ac_simps)
  have int64_range: "i < Int64.zwordsize"
    using range by (simp add: Int64.zwordsize_def)
  have repr_bit:
      "Make.testbit (Int64.repr
        (drop_bit (nat (Make.unsigned y)) (Make.unsigned x)) :: compcert_int64) i =
       Ztestbit (drop_bit (nat (Make.unsigned y)) (Make.unsigned x)) i"
    by (rule Int64.testbit_repr[OF range(1) int64_range])
  show ?thesis
  proof (cases "i + Make.unsigned y < 64")
    case True
    show ?thesis unfolding shru'_def
      using repr_bit range raw True by (simp add: Int64.testbit_def)
  next
    case False
    have above: "64 \<le> i + Make.unsigned y" using False by simp
    have above_specialized: "Int64.zwordsize \<le> i + Make.unsigned y"
      using above by (simp add: Int64.zwordsize_def)
    have no_bit: "\<not> Make.testbit x (i+Make.unsigned y)"
      by (rule Int64.bits_above[OF above_specialized])
    show ?thesis unfolding shru'_def
      using repr_bit range raw False no_bit by (simp add: Int64.testbit_def)
  qed
qed

lemma bits_shr':
  assumes range: "0 \<le> i" "i < 64"
  shows "Make.testbit (shr' x y) i =
    Make.testbit x (if i + Make.unsigned y < 64
      then i + Make.unsigned y else 63)"
proof -
  have shift_nonnegative: "0 \<le> Make.unsigned y"
    using Int.unsigned_range[of y] by simp
  have nat_add: "nat (i+Make.unsigned y) = nat i + nat (Make.unsigned y)"
    using range shift_nonnegative by simp
  have raw:
      "Ztestbit (drop_bit (nat (Make.unsigned y)) (Make.signed 64 x)) i =
       Ztestbit (Make.signed 64 x) (i+Make.unsigned y)"
    using range shift_nonnegative nat_add
    by (simp add: Ztestbit_def bit_drop_bit_eq ac_simps)
  have int64_range: "i < Int64.zwordsize"
    using range by (simp add: Int64.zwordsize_def)
  have repr_bit:
      "Make.testbit (Int64.repr
        (drop_bit (nat (Make.unsigned y)) (Make.signed 64 x)) :: compcert_int64) i =
       Ztestbit (drop_bit (nat (Make.unsigned y)) (Make.signed 64 x)) i"
    by (rule Int64.testbit_repr[OF range(1) int64_range])
  show ?thesis unfolding shr'_def
    using repr_bit Int64.bits_signed[of "i+Make.unsigned y" x]
      range shift_nonnegative raw
    by (simp add: Int64.zwordsize_def)
qed

lemma shl'_mul_two_p:
  "shl' x y = Int64.mul x (Int64.repr (two_p (Make.unsigned y)))"
proof -
  have shift_nonnegative: "0 \<le> Make.unsigned y"
    using Int.unsigned_range[of y] by simp
  have shifted:
      "push_bit (nat (Make.unsigned y)) (Make.unsigned x) =
       Make.unsigned x * two_p (Make.unsigned y)"
    by (rule Zbits.Zshiftl_mul_two_p[OF shift_nonnegative])
  have normalized_power:
      "Int64.eqm (two_p (Make.unsigned y))
        (Make.unsigned (Int64.repr (two_p (Make.unsigned y))))"
    by (rule Int64.eqm_unsigned_repr)
  have product_related:
      "Int64.eqm (Make.unsigned x * two_p (Make.unsigned y))
        (Make.unsigned x *
          Make.unsigned (Int64.repr (two_p (Make.unsigned y))))"
    by (rule Int64.eqm_mult[OF Int64.eqm_refl normalized_power])
  show ?thesis unfolding shl'_def Int64.mul_def shifted
    by (rule Int64.eqm_samerepr[OF product_related])
qed

lemma shl'_one_two_p:
  "shl' Int64.one y =
    Int64.repr (two_p (Make.unsigned y))"
proof -
  have "shl' Int64.one y =
      Int64.mul Int64.one
        (Int64.repr (two_p (Make.unsigned y)))"
    by (rule shl'_mul_two_p)
  also have "... = Int64.mul
      (Int64.repr (two_p (Make.unsigned y))) Int64.one"
    by (rule Int64.mul_commut)
  also have "... = Int64.repr (two_p (Make.unsigned y))"
    by (rule Int64.mul_one)
  finally show ?thesis .
qed

lemma shl'_mul:
  "shl' x y = Int64.mul x (shl' Int64.one y)"
proof -
  have first: "shl' x y = Int64.mul x
      (Int64.repr (two_p (Make.unsigned y)))"
    by (rule shl'_mul_two_p)
  have factor:
      "Int64.repr (two_p (Make.unsigned y)) =
       shl' Int64.one y"
    by (rule sym, rule shl'_one_two_p)
  have second: "Int64.mul x
      (Int64.repr (two_p (Make.unsigned y))) =
      Int64.mul x (shl' Int64.one y)"
    by (rule arg_cong[OF factor])
  show ?thesis using first second by simp
qed

lemma shl'_zero: "shl' x Int.zero = x"
  by (simp add: shl'_def Int.unsigned_zero Int64.repr_unsigned)

lemma shru'_zero: "shru' x Int.zero = x"
  by (simp add: shru'_def Int.unsigned_zero Int64.repr_unsigned)

lemma shr'_zero: "shr' x Int.zero = x"
  by (simp add: shr'_def Int.unsigned_zero Int64.repr_signed)

lemma wide_shift_add:
  assumes "Int.ltu y iwordsize'" "Int.ltu z iwordsize'"
  shows "wide_shift (Int.add y z) = Int64.add (wide_shift y) (wide_shift z)"
proof -
  have y_less: "Make.unsigned y < 64"
    using assms(1) iwordsize'_unsigned by (simp add: Int.ltu_def)
  have z_less: "Make.unsigned z < 64"
    using assms(2) iwordsize'_unsigned by (simp add: Int.ltu_def)
  have y_nonnegative: "0 \<le> Make.unsigned y" using Int.unsigned_range[of y] by simp
  have z_nonnegative: "0 \<le> Make.unsigned z" using Int.unsigned_range[of z] by simp
  have sum_nonnegative: "0 \<le> Make.unsigned y + Make.unsigned z"
    using y_nonnegative z_nonnegative by linarith
  have sum_upper: "Make.unsigned y + Make.unsigned z \<le> Int.max_unsigned"
    using y_less z_less by (simp add: Int.max_unsigned_def Int.modulus_def; linarith)
  have source_add:
      "Make.unsigned (Int.add y z) = Make.unsigned y + Make.unsigned z"
    unfolding Int.add_def by (rule Int.unsigned_repr[OF sum_nonnegative sum_upper])
  have left:
      "wide_shift (Int.add y z) =
       Int64.repr (Make.unsigned y + Make.unsigned z)"
    unfolding wide_shift_def using source_add by simp
  have right:
      "Int64.add (wide_shift y) (wide_shift z) =
       Int64.repr (Make.unsigned y + Make.unsigned z)"
    unfolding Int64.add_def
    using wide_shift_unsigned[of y] wide_shift_unsigned[of z] by simp
  show ?thesis using left right by simp
qed

lemma wide_shift_iwordsize:
  "wide_shift iwordsize' = Int64.iwordsize"
  by (simp add: wide_shift_def iwordsize'_unsigned
      Int64.iwordsize_def Int64.zwordsize_def)

lemma shrx'_zero:
  "shrx' x Int.zero = x"
  using Int64.shrx_zero[of x] wide_shift_zero
  by (simp add: shrx'_as_shrx Int64.zwordsize_def)

lemma shr_carry'_as_shr_carry:
  "shr_carry' x y = Make.shr_carry 64 x (wide_shift y)"
  unfolding shr_carry'_def Int64.shr_carry_def
  using shl'_as_shl[of Int64.one y] by simp

lemma wide_shift_repr_63:
  "wide_shift (Int.repr 63) = Int64.repr 63"
  by (simp add: wide_shift_def Int.unsigned_repr_eq Int.modulus_def)

lemma wide_shift_sub_64:
  assumes "Make.unsigned y < 64"
  shows "wide_shift (Int.sub (Int.repr 64) y) =
    Int64.sub Int64.iwordsize (wide_shift y)"
proof -
  have source_nonnegative: "0 \<le> 64 - Make.unsigned y"
    using assms by simp
  have source_upper: "64 - Make.unsigned y \<le> Int.max_unsigned"
    using Int.unsigned_range[of y] assms
    by (simp add: Int.max_unsigned_def Int.modulus_def; linarith)
  have source_value:
      "Make.unsigned (Int.sub (Int.repr 64) y) =
       64 - Make.unsigned y"
    unfolding Int.sub_def
    using Int.unsigned_repr[of 64] Int.unsigned_repr[OF source_nonnegative source_upper]
    by (simp add: Int.max_unsigned_def Int.modulus_def)
  have target_value:
      "Int64.sub Int64.iwordsize (wide_shift y) =
       Int64.repr (64-Make.unsigned y)"
    unfolding Int64.sub_def using Int64.unsigned_repr_wordsize
      wide_shift_unsigned[of y] by (simp add: Int64.zwordsize_def)
  have left_value:
      "wide_shift (Int.sub (Int.repr 64) y) =
       Int64.repr (64-Make.unsigned y)"
    unfolding wide_shift_def using source_value by simp
  show ?thesis using left_value target_value by simp
qed

lemma wide_shift_sub_small:
  assumes order: "Make.unsigned b \<le> Make.unsigned a"
    and upper: "Make.unsigned a < 64"
  shows "wide_shift (Int.sub a b) =
    Int64.sub (wide_shift a) (wide_shift b)"
proof -
  have source_value:
      "Make.unsigned (Int.sub a b) = Make.unsigned a - Make.unsigned b"
  proof -
    have difference_nonnegative: "0 \<le> Make.unsigned a - Make.unsigned b"
      using order by linarith
    have difference_upper:
        "Make.unsigned a - Make.unsigned b \<le> Int.max_unsigned"
      using Int.unsigned_range_2[of a] Int.unsigned_range[of b] by linarith
    show ?thesis unfolding Int.sub_def
      by (rule Int.unsigned_repr[OF difference_nonnegative difference_upper])
  qed
  have difference_nonnegative: "0 \<le> Make.unsigned a - Make.unsigned b"
    using order by linarith
  have difference_upper:
      "Make.unsigned a - Make.unsigned b \<le> Int64.max_unsigned"
    using upper Int.unsigned_range[of b]
    by (simp add: Int64.max_unsigned_def Int64.modulus_def; linarith)
  have target_value:
      "Int64.sub (wide_shift a) (wide_shift b) =
       Int64.repr (Make.unsigned a-Make.unsigned b)"
    unfolding Int64.sub_def using wide_shift_unsigned[of a]
      wide_shift_unsigned[of b] by simp
  have left_value:
      "wide_shift (Int.sub a b) =
       Int64.repr (Make.unsigned a-Make.unsigned b)"
    unfolding wide_shift_def using source_value by simp
  show ?thesis using left_value target_value by simp
qed

theorem shrx'_carry:
  assumes shift_bound:
    "Int.ltu y (Int.repr 63)"
  shows "shrx' x y = Int64.add (shr' x y) (shr_carry' x y)"
proof -
  have source_limit:
      "Make.unsigned (Int.repr 63) = 63"
    by (simp add: Int.unsigned_repr_eq Int.modulus_def)
  have source_less: "Make.unsigned y < 63"
    using shift_bound source_limit by (simp add: Int.ltu_def)
  have target_limit:
      "Make.unsigned (Int64.repr 63) = 63"
    by (simp add: Int64.unsigned_repr_eq Int64.modulus_def)
  have target_bound:
      "Int64.ltu (wide_shift y) (Int64.repr 63)"
    using source_less target_limit wide_shift_unsigned[of y]
    by (simp add: Int64.ltu_def)
  have target_bound_generic:
      "Int64.ltu (wide_shift y)
        (Int64.repr (Int64.zwordsize-1))"
    using target_bound by (simp add: Int64.zwordsize_def)
  have generic:
      "Make.shrx 64 x (wide_shift y) =
       Int64.add (Make.shr 64 x (wide_shift y))
         (Make.shr_carry 64 x (wide_shift y))"
    by (rule Int64.shrx_carry[OF target_bound_generic])
  show ?thesis using generic
    by (simp add: shrx'_as_shrx shr'_as_shr shr_carry'_as_shr_carry)
qed

theorem shrx'_shr_2:
  assumes shift_bound:
    "Int.ltu y (Int.repr 63)"
  shows "shrx' x y =
    shr' (Int64.add x
      (shru' (shr' x (Int.repr 63))
        (Int.sub (Int.repr 64) y))) y"
proof -
  have source_limit:
      "Make.unsigned (Int.repr 63) = 63"
    by (simp add: Int.unsigned_repr_eq Int.modulus_def)
  have source_less: "Make.unsigned y < 63"
    using shift_bound source_limit by (simp add: Int.ltu_def)
  have target_limit:
      "Make.unsigned (Int64.repr 63) = 63"
    by (simp add: Int64.unsigned_repr_eq Int64.modulus_def)
  have target_bound:
      "Int64.ltu (wide_shift y) (Int64.repr 63)"
    using source_less target_limit wide_shift_unsigned[of y]
    by (simp add: Int64.ltu_def)
  have target_bound_generic:
      "Int64.ltu (wide_shift y)
        (Int64.repr (Int64.zwordsize-1))"
    using target_bound by (simp add: Int64.zwordsize_def)
  have widened_difference:
      "wide_shift (Int.sub (Int.repr 64) y) =
       Int64.sub Int64.iwordsize (wide_shift y)"
    by (rule wide_shift_sub_64) (use source_less in linarith)
  have generic:
      "Make.shrx 64 x (wide_shift y) =
       Make.shr 64
        (Int64.add x
          (Int64.shru (Make.shr 64 x (Int64.repr 63))
            (Int64.sub Int64.iwordsize (wide_shift y))))
        (wide_shift y)"
    using Int64.shrx_shr_2[OF target_bound_generic, of x]
    by (simp add: Int64.zwordsize_def)
  show ?thesis using generic widened_difference wide_shift_repr_63
    by (simp add: shrx'_as_shrx shr'_as_shr shru'_as_shru)
qed

lemma int_ltu_2_inv:
  assumes y_bound: "Int.ltu y iwordsize'"
    and z_bound: "Int.ltu z iwordsize'"
    and sum_bound:
      "Int.unsigned (Int.add y z) \<le> Int.unsigned iwordsize'"
  shows
    "Int.unsigned y = Int64.unsigned (wide_shift y) \<and>
     Int.unsigned z = Int64.unsigned (wide_shift z) \<and>
     Int64.ltu (wide_shift y) Int64.iwordsize \<and>
     Int64.ltu (wide_shift z) Int64.iwordsize \<and>
     Int.unsigned (Int.add y z) =
       Int64.unsigned (Int64.add (wide_shift y) (wide_shift z)) \<and>
     Int64.add (wide_shift y) (wide_shift z) =
       Int64.repr (Int.unsigned (Int.add y z))"
proof -
  have y_value: "Int64.unsigned (wide_shift y) = Int.unsigned y"
    by (rule wide_shift_unsigned)
  have z_value: "Int64.unsigned (wide_shift z) = Int.unsigned z"
    by (rule wide_shift_unsigned)
  have y_target: "Int64.ltu (wide_shift y) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF y_bound])
  have z_target: "Int64.ltu (wide_shift z) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF z_bound])
  have widened_add:
      "wide_shift (Int.add y z) = Int64.add (wide_shift y) (wide_shift z)"
    by (rule wide_shift_add[OF y_bound z_bound])
  have sum_value:
      "Int64.unsigned (Int64.add (wide_shift y) (wide_shift z)) =
       Int.unsigned (Int.add y z)"
    using wide_shift_unsigned[of "Int.add y z"] widened_add by simp
  have sum_nonnegative: "0 \<le> Int.unsigned (Int.add y z)"
    using Int.unsigned_range[of "Int.add y z"] by simp
  have source_limit: "Int.unsigned iwordsize' = 64"
    by (simp add: iwordsize'_unsigned)
  have target_limit: "Int.unsigned (Int.add y z) \<le> Int64.max_unsigned"
    using sum_bound source_limit
    by (simp add: Int64.max_unsigned_def Int64.modulus_def; linarith)
  have reconstructed:
      "Int64.repr (Int.unsigned (Int.add y z)) =
       Int64.add (wide_shift y) (wide_shift z)"
    using Int64.unsigned_repr[OF sum_nonnegative target_limit] sum_value
      Int64.repr_unsigned[of "Int64.add (wide_shift y) (wide_shift z)"]
    by metis
  show ?thesis
    using y_value z_value y_target z_target sum_value reconstructed by simp
qed

lemma or_ror':
  assumes "Int.ltu y iwordsize'" "Int.ltu z iwordsize'"
    "Int.add y z = iwordsize'"
  shows "Make.ror 64 x (Int64.repr (Make.unsigned z)) =
    Int64.or (shl' x y) (shru' x z)"
proof -
  have y_ltu: "Int64.ltu (wide_shift y) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(1)])
  have z_ltu: "Int64.ltu (wide_shift z) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(2)])
  have widened_add:
      "wide_shift (Int.add y z) = Int64.add (wide_shift y) (wide_shift z)"
    by (rule wide_shift_add[OF assms(1,2)])
  have sum: "Int64.add (wide_shift y) (wide_shift z) = Int64.iwordsize"
    using assms(3) widened_add wide_shift_iwordsize by simp
  have generic:
      "Make.ror 64 x (wide_shift z) =
       Int64.or (Int64.shl x (wide_shift y)) (Int64.shru x (wide_shift z))"
    by (rule Int64.or_ror[OF y_ltu z_ltu sum])
  show ?thesis using generic by (simp add: wide_shift_def shl'_as_shl shru'_as_shru)
qed

lemma shl'_shl':
  assumes "Int.ltu y iwordsize'" "Int.ltu z iwordsize'"
    "Int.ltu (Int.add y z) iwordsize'"
  shows "shl' (shl' x y) z = shl' x (Int.add y z)"
proof -
  have y_ltu: "Int64.ltu (wide_shift y) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(1)])
  have z_ltu: "Int64.ltu (wide_shift z) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(2)])
  have sum_ltu: "Int64.ltu (wide_shift (Int.add y z)) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(3)])
  have widened_add:
      "wide_shift (Int.add y z) = Int64.add (wide_shift y) (wide_shift z)"
    by (rule wide_shift_add[OF assms(1,2)])
  have generic:
      "Make.shl (Make.shl x (wide_shift y)) (wide_shift z) =
       Int64.shl x (Int64.add (wide_shift y) (wide_shift z))"
    by (rule Int64.shl_shl[OF y_ltu z_ltu])
      (use sum_ltu widened_add in simp)
  show ?thesis using generic widened_add by (simp add: shl'_as_shl)
qed

lemma shru'_shru':
  assumes "Int.ltu y iwordsize'" "Int.ltu z iwordsize'"
    "Int.ltu (Int.add y z) iwordsize'"
  shows "shru' (shru' x y) z = shru' x (Int.add y z)"
proof -
  have y_ltu: "Int64.ltu (wide_shift y) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(1)])
  have z_ltu: "Int64.ltu (wide_shift z) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(2)])
  have sum_ltu: "Int64.ltu (wide_shift (Int.add y z)) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(3)])
  have widened_add:
      "wide_shift (Int.add y z) = Int64.add (wide_shift y) (wide_shift z)"
    by (rule wide_shift_add[OF assms(1,2)])
  have generic:
      "Make.shru (Make.shru x (wide_shift y)) (wide_shift z) =
       Int64.shru x (Int64.add (wide_shift y) (wide_shift z))"
    by (rule Int64.shru_shru[OF y_ltu z_ltu])
      (use sum_ltu widened_add in simp)
  show ?thesis using generic widened_add by (simp add: shru'_as_shru)
qed

lemma shr'_shr':
  assumes "Int.ltu y iwordsize'" "Int.ltu z iwordsize'"
    "Int.ltu (Int.add y z) iwordsize'"
  shows "shr' (shr' x y) z = shr' x (Int.add y z)"
proof -
  have y_ltu: "Int64.ltu (wide_shift y) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(1)])
  have z_ltu: "Int64.ltu (wide_shift z) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(2)])
  have sum_ltu: "Int64.ltu (wide_shift (Int.add y z)) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF assms(3)])
  have widened_add:
      "wide_shift (Int.add y z) = Int64.add (wide_shift y) (wide_shift z)"
    by (rule wide_shift_add[OF assms(1,2)])
  have generic:
      "Make.shr 64 (Make.shr 64 x (wide_shift y)) (wide_shift z) =
       Make.shr 64 x (Int64.add (wide_shift y) (wide_shift z))"
    by (rule Int64.shr_shr[OF y_ltu z_ltu])
      (use sum_ltu widened_add in simp)
  show ?thesis using generic widened_add by (simp add: shr'_as_shr)
qed

theorem shru'_shl':
  assumes y_bound: "Int.ltu y iwordsize'" and z_bound: "Int.ltu z iwordsize'"
  shows "shru' (shl' x y) z =
    (if Int.ltu z y
     then shl' (Make.zero_ext (64-Make.unsigned y) x) (Make.sub y z)
     else Make.zero_ext (64-Make.unsigned z) (shru' x (Make.sub z y)))"
proof -
  have y_target: "Int64.ltu (wide_shift y) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF y_bound])
  have z_target: "Int64.ltu (wide_shift z) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF z_bound])
  have y_range: "Make.unsigned y < 64"
    using y_bound iwordsize'_unsigned by (simp add: Int.ltu_def)
  have z_range: "Make.unsigned z < 64"
    using z_bound iwordsize'_unsigned by (simp add: Int.ltu_def)
  have choice:
      "Int64.ltu (wide_shift z) (wide_shift y) = Int.ltu z y"
    using wide_shift_unsigned[of z] wide_shift_unsigned[of y]
    by (simp add: Int64.ltu_def Int.ltu_def)
  have generic:
      "Make.shru (Make.shl x (wide_shift y)) (wide_shift z) =
       (if Int64.ltu (wide_shift z) (wide_shift y)
        then Make.shl
          (Make.zero_ext (Int64.zwordsize-Make.unsigned (wide_shift y)) x)
          (Make.sub (wide_shift y) (wide_shift z))
        else Make.zero_ext (Int64.zwordsize-Make.unsigned (wide_shift z))
          (Make.shru x (Make.sub (wide_shift z) (wide_shift y))))"
    by (rule Int64.shru_shl[OF y_target z_target])
  show ?thesis
  proof (cases "Int.ltu z y")
    case True
    have order: "Make.unsigned z \<le> Make.unsigned y"
      using True by (simp add: Int.ltu_def)
    have difference:
        "wide_shift (Make.sub y z) = Make.sub (wide_shift y) (wide_shift z)"
      by (rule wide_shift_sub_small[OF order y_range])
    show ?thesis using generic choice True difference
      by (simp add: shl'_as_shl shru'_as_shru wide_shift_unsigned
          Int64.zwordsize_def)
  next
    case False
    have order: "Make.unsigned y \<le> Make.unsigned z"
      using False by (simp add: Int.ltu_def)
    have difference:
        "wide_shift (Make.sub z y) = Make.sub (wide_shift z) (wide_shift y)"
      by (rule wide_shift_sub_small[OF order z_range])
    show ?thesis using generic choice False difference
      by (simp add: shl'_as_shl shru'_as_shru wide_shift_unsigned
          Int64.zwordsize_def)
  qed
qed

theorem shr'_shl':
  assumes y_bound: "Int.ltu y iwordsize'" and z_bound: "Int.ltu z iwordsize'"
  shows "shr' (shl' x y) z =
    (if Int.ltu z y
     then shl' (Make.sign_ext (64-Make.unsigned y) x) (Make.sub y z)
     else Make.sign_ext (64-Make.unsigned z) (shr' x (Make.sub z y)))"
proof -
  have y_target: "Int64.ltu (wide_shift y) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF y_bound])
  have z_target: "Int64.ltu (wide_shift z) Int64.iwordsize"
    by (rule wide_shift_ltu_iwordsize[OF z_bound])
  have y_range: "Make.unsigned y < 64"
    using y_bound iwordsize'_unsigned by (simp add: Int.ltu_def)
  have z_range: "Make.unsigned z < 64"
    using z_bound iwordsize'_unsigned by (simp add: Int.ltu_def)
  have choice:
      "Int64.ltu (wide_shift z) (wide_shift y) = Int.ltu z y"
    using wide_shift_unsigned[of z] wide_shift_unsigned[of y]
    by (simp add: Int64.ltu_def Int.ltu_def)
  have generic:
      "Make.shr 64 (Make.shl x (wide_shift y)) (wide_shift z) =
       (if Int64.ltu (wide_shift z) (wide_shift y)
        then Make.shl
          (Make.sign_ext (Int64.zwordsize-Make.unsigned (wide_shift y)) x)
          (Make.sub (wide_shift y) (wide_shift z))
        else Make.sign_ext (Int64.zwordsize-Make.unsigned (wide_shift z))
          (Make.shr 64 x (Make.sub (wide_shift z) (wide_shift y))))"
    by (rule Int64.shr_shl[OF y_target z_target])
  show ?thesis
  proof (cases "Int.ltu z y")
    case True
    have order: "Make.unsigned z \<le> Make.unsigned y"
      using True by (simp add: Int.ltu_def)
    have difference:
        "wide_shift (Make.sub y z) = Make.sub (wide_shift y) (wide_shift z)"
      by (rule wide_shift_sub_small[OF order y_range])
    show ?thesis using generic choice True difference
      by (simp add: shl'_as_shl shr'_as_shr wide_shift_unsigned
          Int64.zwordsize_def)
  next
    case False
    have order: "Make.unsigned y \<le> Make.unsigned z"
      using False by (simp add: Int.ltu_def)
    have difference:
        "wide_shift (Make.sub z y) = Make.sub (wide_shift z) (wide_shift y)"
      by (rule wide_shift_sub_small[OF order z_range])
    show ?thesis using generic choice False difference
      by (simp add: shl'_as_shl shr'_as_shr wide_shift_unsigned
          Int64.zwordsize_def)
  qed
qed

lemma shl'_zero_ext:
  assumes "0 \<le> n"
  shows "shl' (Make.zero_ext n x) m =
    Make.zero_ext (n + Make.unsigned m) (shl' x m)"
  using Int64.shl_zero_ext[OF assms, of x "wide_shift m"]
  by (simp add: shl'_as_shl wide_shift_unsigned)

lemma shl'_sign_ext:
  assumes "0 < n"
  shows "shl' (Make.sign_ext n x) m =
    Make.sign_ext (n + Make.unsigned m) (shl' x m)"
  using Int64.shl_sign_ext[OF assms, of x "wide_shift m"]
  by (simp add: shl'_as_shl wide_shift_unsigned)

lemma shru'_zero_ext:
  assumes "0 \<le> n"
  shows "shru' (Make.zero_ext (n + Make.unsigned m) x) m =
    Make.zero_ext n (shru' x m)"
  using Int64.shru_zero_ext[OF assms, of "wide_shift m" x]
  by (simp add: shru'_as_shru wide_shift_unsigned)

lemma shru'_zero_ext_0:
  assumes "n \<le> Make.unsigned m"
  shows "shru' (Make.zero_ext n x) m = Make.zero"
  using Int64.shru_zero_ext_0[of n "wide_shift m" x] assms
  by (simp add: shru'_as_shru wide_shift_unsigned)

lemma shr'_sign_ext:
  assumes "0 < n" "n + Make.unsigned m < Int64.zwordsize"
  shows "shr' (Make.sign_ext (n + Make.unsigned m) x) m =
    Make.sign_ext n (shr' x m)"
  using Int64.shr_sign_ext[OF assms(1), of "wide_shift m" x]
    assms wide_shift_unsigned[of m]
  by (simp add: shr'_as_shr)

lemma zero_ext_shru'_min:
  assumes "Int.ltu n iwordsize'"
  shows "Make.zero_ext s (shru' x n) =
    Make.zero_ext (min s (Int64.zwordsize - Make.unsigned n)) (shru' x n)"
  using Int64.zero_ext_shru_min[OF wide_shift_ltu_iwordsize[OF assms], of s x]
  by (simp add: shru'_as_shru wide_shift_unsigned)

lemma sign_ext_shr'_min:
  assumes "Int.ltu n iwordsize'"
  shows "Make.sign_ext s (shr' x n) =
    Make.sign_ext (min s (Int64.zwordsize - Make.unsigned n)) (shr' x n)"
  using Int64.sign_ext_shr_min[OF wide_shift_ltu_iwordsize[OF assms], of s x]
  by (simp add: shr'_as_shr wide_shift_unsigned)

lemma shl'_zero_ext_min:
  assumes "Int.ltu n iwordsize'"
  shows "shl' (Make.zero_ext s x) n =
    shl' (Make.zero_ext (min s (Int64.zwordsize - Make.unsigned n)) x) n"
  using Int64.shl_zero_ext_min[OF wide_shift_ltu_iwordsize[OF assms], of s x]
  by (simp add: shl'_as_shl wide_shift_unsigned)

lemma shl'_sign_ext_min:
  assumes "Int.ltu n iwordsize'"
  shows "shl' (Make.sign_ext s x) n =
    shl' (Make.sign_ext (min s (Int64.zwordsize - Make.unsigned n)) x) n"
  using Int64.shl_sign_ext_min[OF wide_shift_ltu_iwordsize[OF assms], of s x]
  by (simp add: shl'_as_shl wide_shift_unsigned)

definition one_bits' :: "compcert_int64 \<Rightarrow> compcert_int32 list" where
  "one_bits' x = map Make.repr (Z_one_bits 64 (Make.unsigned x) 0)"

definition is_power2' :: "compcert_int64 \<Rightarrow> compcert_int32 option" where
  "is_power2' x =
    (case Z_one_bits 64 (Make.unsigned x) 0 of
      [i] \<Rightarrow> Some (Make.repr i)
    | _ \<Rightarrow> None)"

lemma one_bits'_range:
  assumes "i \<in> set (one_bits' x)"
  shows "Make.ltu i iwordsize'"
proof -
  obtain raw where raw_member:
      "raw \<in> set (Z_one_bits 64 (Make.unsigned x) 0)"
    and i_def: "i = (Make.repr raw :: compcert_int32)"
    using assms unfolding one_bits'_def by auto
  have raw_range: "0 \<le> raw \<and> raw < 64"
    using Zbits.Z_one_bits_range[OF raw_member] by simp
  have raw_unsigned: "Make.unsigned i = raw"
    using raw_range i_def
    by (simp add: Int.unsigned_repr_eq Int.modulus_def mod_pos_pos_trivial)
  have limit_unsigned: "Make.unsigned iwordsize' = 64"
    by (simp add: iwordsize'_def Int.unsigned_repr_eq Int.modulus_def)
  show ?thesis using raw_range raw_unsigned limit_unsigned
    by (simp add: Int.ltu_def)
qed

fun int_of_one_bits' :: "compcert_int32 list \<Rightarrow> compcert_int64" where
  "int_of_one_bits' [] = Make.zero"
| "int_of_one_bits' (a#rest) =
    Make.add (shl' Make.one a) (int_of_one_bits' rest)"

lemma int_of_one_bits'_map:
  assumes range: "\<And>i. i \<in> set raw \<Longrightarrow> 0 \<le> i \<and> i < 64"
  shows "int_of_one_bits' (map (Make.repr :: int \<Rightarrow> compcert_int32) raw) =
    (Make.repr (powerserie raw) :: compcert_int64)"
  using range
proof (induction raw)
  case Nil
  then show ?case by (simp add: Int64.zero_def)
next
  case (Cons a rest)
  have a_range: "0 \<le> a \<and> a < 64" by (rule Cons.prems) simp
  have rest_range: "\<And>i. i \<in> set rest \<Longrightarrow> 0 \<le> i \<and> i < 64"
    by (rule Cons.prems) simp
  have ih: "int_of_one_bits' (map (Make.repr :: int \<Rightarrow> compcert_int32) rest) =
      (Make.repr (powerserie rest) :: compcert_int64)"
    by (rule Cons.IH[OF rest_range])
  have unsigned_a:
      "Make.unsigned (Make.repr a :: compcert_int32) = a"
  proof (rule Int.unsigned_repr)
    show "0 \<le> a" using a_range by simp
    show "a \<le> Int.max_unsigned"
      using a_range by (simp add: Int.max_unsigned_def Int.modulus_def)
  qed
  have shifted:
      "shl' (Make.one::compcert_int64) (Make.repr a :: compcert_int32) =
       (Make.repr (two_p a) :: compcert_int64)"
    using shl'_one_two_p[of "Make.repr a :: compcert_int32"] unsigned_a by simp
  have left_related:
      "Int64.eqm
        (Make.unsigned (Make.repr (two_p a) :: compcert_int64)) (two_p a)"
    by (rule Int64.eqm_sym, rule Int64.eqm_unsigned_repr)
  have right_related:
      "Int64.eqm
        (Make.unsigned (Make.repr (powerserie rest) :: compcert_int64))
        (powerserie rest)"
    by (rule Int64.eqm_sym, rule Int64.eqm_unsigned_repr)
  have sum_related:
      "Int64.eqm
        (Make.unsigned (Make.repr (two_p a) :: compcert_int64) +
         Make.unsigned (Make.repr (powerserie rest) :: compcert_int64))
        (two_p a + powerserie rest)"
    by (rule Int64.eqm_add[OF left_related right_related])
  have addition:
      "Make.add (Make.repr (two_p a) :: compcert_int64)
        (Make.repr (powerserie rest) :: compcert_int64) =
       (Make.repr (two_p a + powerserie rest) :: compcert_int64)"
    unfolding Int64.add_def by (rule Int64.eqm_samerepr[OF sum_related])
  show ?case using ih shifted addition by simp
qed

lemma one_bits'_decomp:
  "x = int_of_one_bits' (one_bits' x)"
proof -
  let ?raw = "Z_one_bits 64 (Make.unsigned x) 0"
  have unsigned_range64:
      "0 \<le> Make.unsigned x \<and> Make.unsigned x < two_power_nat 64"
    using Int64.unsigned_range[of x]
    by (simp add: Int64.modulus_def two_power_nat_def)
  have unsigned_nonnegative: "0 \<le> Make.unsigned x"
    using unsigned_range64 by simp
  have unsigned_below: "Make.unsigned x < two_power_nat 64"
    using unsigned_range64 by simp
  have raw_range: "\<And>i. i \<in> set ?raw \<Longrightarrow> 0 \<le> i \<and> i < 64"
  proof -
    fix i
    assume member: "i \<in> set ?raw"
    show "0 \<le> i \<and> i < 64"
      using Zbits.Z_one_bits_range[OF member] by simp
  qed
  have power_sum: "Make.unsigned x = powerserie ?raw"
    by (rule Zbits.Z_one_bits_powerserie[OF unsigned_nonnegative unsigned_below])
  have reconstructed:
      "int_of_one_bits' (map (Make.repr :: int \<Rightarrow> compcert_int32) ?raw) =
       (Make.repr (powerserie ?raw) :: compcert_int64)"
    by (rule int_of_one_bits'_map[OF raw_range])
  have original: "(Make.repr (Make.unsigned x) :: compcert_int64) = x"
    by (rule Int64.repr_unsigned)
  show ?thesis unfolding one_bits'_def
    using reconstructed power_sum original by simp
qed

lemma is_power2'_rng:
  assumes recognized: "is_power2' n = Some logarithm"
  shows "0 \<le> Make.unsigned logarithm \<and> Make.unsigned logarithm < 64"
proof -
  let ?bits = "Z_one_bits 64 (Make.unsigned n) 0"
  obtain raw where bits_singleton: "?bits = [raw]"
    and logarithm_def: "logarithm = (Make.repr raw :: compcert_int32)"
    using recognized unfolding is_power2'_def
    by (cases ?bits; auto split: list.splits)
  have raw_member: "raw \<in> set ?bits" using bits_singleton by simp
  have raw_range: "0 \<le> raw \<and> raw < 64"
    using Zbits.Z_one_bits_range[OF raw_member] by simp
  have unsigned_raw: "Make.unsigned logarithm = raw"
  proof -
    have "Make.unsigned (Make.repr raw :: compcert_int32) = raw"
    proof (rule Int.unsigned_repr)
      show "0 \<le> raw" using raw_range by simp
      show "raw \<le> Int.max_unsigned"
        using raw_range by (simp add: Int.max_unsigned_def Int.modulus_def)
    qed
    then show ?thesis using logarithm_def by simp
  qed
  show ?thesis using raw_range unsigned_raw by simp
qed

lemma is_power2'_range:
  assumes "is_power2' n = Some logarithm"
  shows "Make.ltu logarithm iwordsize'"
proof -
  have logarithm_range:
      "0 \<le> Make.unsigned logarithm \<and> Make.unsigned logarithm < 64"
    by (rule is_power2'_rng[OF assms])
  have limit: "Make.unsigned iwordsize' = 64"
    by (simp add: iwordsize'_def Int.unsigned_repr_eq Int.modulus_def)
  show ?thesis using logarithm_range limit by (simp add: Int.ltu_def)
qed

lemma is_power2'_correct:
  assumes recognized: "is_power2' n = Some logarithm"
  shows "Make.unsigned n = two_p (Make.unsigned logarithm)"
proof -
  let ?bits = "Z_one_bits 64 (Make.unsigned n) 0"
  obtain raw where bits_singleton: "?bits = [raw]"
    and logarithm_def: "logarithm = (Make.repr raw :: compcert_int32)"
    using recognized unfolding is_power2'_def
    by (cases ?bits; auto split: list.splits)
  have unsigned_range64:
      "0 \<le> Make.unsigned n" "Make.unsigned n < two_power_nat 64"
    using Int64.unsigned_range[of n]
    by (simp_all add: Int64.modulus_def two_power_nat_def)
  have decomposition:
      "Make.unsigned n = powerserie ?bits"
    by (rule Zbits.Z_one_bits_powerserie[OF unsigned_range64])
  have raw_member: "raw \<in> set ?bits" using bits_singleton by simp
  have raw_range: "0 \<le> raw \<and> raw < 64"
    using Zbits.Z_one_bits_range[OF raw_member] by simp
  have unsigned_raw: "Make.unsigned logarithm = raw"
  proof -
    have "Make.unsigned (Make.repr raw :: compcert_int32) = raw"
    proof (rule Int.unsigned_repr)
      show "0 \<le> raw" using raw_range by simp
      show "raw \<le> Int.max_unsigned"
        using raw_range by (simp add: Int.max_unsigned_def Int.modulus_def)
    qed
    then show ?thesis using logarithm_def by simp
  qed
  show ?thesis using decomposition bits_singleton unsigned_raw by simp
qed

lemma mul_pow2':
  assumes "is_power2' n = Some logarithm"
  shows "Make.mul x n = shl' x logarithm"
proof -
  have power: "Make.unsigned n = two_p (Make.unsigned logarithm)"
    by (rule is_power2'_correct[OF assms])
  have n_repr: "n = (Make.repr (Make.unsigned n) :: compcert_int64)"
    by (rule sym, rule Int64.repr_unsigned)
  have shifted: "shl' x logarithm = Make.mul x
      (Make.repr (two_p (Make.unsigned logarithm)) :: compcert_int64)"
    by (rule shl'_mul_two_p)
  show ?thesis using n_repr shifted power by simp
qed

lemma divu_pow2':
  assumes recognized: "is_power2' n = Some logarithm"
  shows "Make.divu x n = shru' x logarithm"
proof -
  have logarithm_range:
      "0 \<le> Make.unsigned logarithm \<and> Make.unsigned logarithm < 64"
    by (rule is_power2'_rng[OF recognized])
  have power: "Make.unsigned n = two_p (Make.unsigned logarithm)"
    by (rule is_power2'_correct[OF recognized])
  have shift:
      "drop_bit (nat (Make.unsigned logarithm)) (Make.unsigned x) =
       Make.unsigned x div two_p (Make.unsigned logarithm)"
    by (rule Zbits.Zshiftr_div_two_p) (use logarithm_range in simp)
  show ?thesis
    unfolding Int64.divu_def shru'_def power shift by simp
qed

definition loword :: "compcert_int64 \<Rightarrow> compcert_int32" where
  "loword n = Make.repr (Make.unsigned n)"

definition hiword :: "compcert_int64 \<Rightarrow> compcert_int32" where
  "hiword n = Make.repr
    (Make.unsigned (Make.shru n (Make.repr 32)))"

definition ofwords :: "compcert_int32 \<Rightarrow> compcert_int32 \<Rightarrow> compcert_int64" where
  "ofwords high low = Make.or
    (Make.shl (Make.repr (Make.unsigned high)) (Make.repr 32))
    (Make.repr (Make.unsigned low))"

lemma bits_loword:
  assumes range: "0 \<le> i" "i < 32"
  shows "Make.testbit (loword n) i = Make.testbit n i"
proof -
  have int_range: "i < Int.zwordsize"
    using range by (simp add: Int.zwordsize_def)
  have repr_bit:
      "Make.testbit (Make.repr (Make.unsigned n) :: compcert_int32) i =
       Ztestbit (Make.unsigned n) i"
    by (rule Int.testbit_repr[OF range(1) int_range])
  show ?thesis unfolding loword_def
    using repr_bit by (simp add: Int64.testbit_def)
qed

lemma bits_hiword:
  assumes range: "0 \<le> i" "i < 32"
  shows "Make.testbit (hiword n) i = Make.testbit n (i+32)"
proof -
  have int_range: "i < Int.zwordsize"
    using range by (simp add: Int.zwordsize_def)
  have int64_range: "0 \<le> i" "i < Int64.zwordsize"
    using range by (simp_all add: Int64.zwordsize_def)
  have shift_unsigned:
      "Make.unsigned (Make.repr 32 :: compcert_int64) = 32"
    by (simp add: Int64.unsigned_repr_eq Int64.modulus_def)
  have shifted_inside: "i + 32 < Int64.zwordsize"
    using range by (simp add: Int64.zwordsize_def)
  have shift_bit:
      "Make.testbit (Make.shru n (Make.repr 32 :: compcert_int64)) i =
       Make.testbit n (i+32)"
    using Int64.bits_shru[OF int64_range, of n "Make.repr 32"]
      shift_unsigned shifted_inside by simp
  have repr_bit:
      "Make.testbit (Make.repr
        (Make.unsigned (Make.shru n (Make.repr 32 :: compcert_int64))) ::
        compcert_int32) i =
       Ztestbit (Make.unsigned (Make.shru n (Make.repr 32 :: compcert_int64))) i"
    by (rule Int.testbit_repr[OF range(1) int_range])
  show ?thesis unfolding hiword_def
    using repr_bit shift_bit
    by (simp add: Int64.testbit_def)
qed

lemma int64_signed_repr_exact:
  assumes "Int64.min_signed \<le> z" "z \<le> Int64.max_signed"
  shows "Make.signed 64 (Make.repr z :: compcert_int64) = z"
proof (cases "0 \<le> z")
  case True
  have z_below_half: "z < Int64.half_modulus"
    using assms by (simp add: Int64.max_signed_def)
  have z_below_modulus: "z < Int64.modulus"
    using z_below_half Int64.half_modulus_modulus Int64.half_modulus_pos by linarith
  have z_mod: "z mod Int64.modulus = z"
    by (rule mod_pos_pos_trivial[OF True z_below_modulus])
  show ?thesis by (simp add: Int64.signed_repr_eq z_mod z_below_half)
next
  case False
  have z_negative: "z < 0" using False by simp
  have min_value: "Int64.min_signed = - Int64.half_modulus"
    by (simp add: Int64.min_signed_def)
  have shifted_nonnegative: "0 \<le> z + Int64.modulus"
    using assms min_value Int64.half_modulus_modulus Int64.half_modulus_pos by linarith
  have shifted_below: "z + Int64.modulus < Int64.modulus" using z_negative by simp
  have shifted_mod:
      "(z + Int64.modulus) mod Int64.modulus = z + Int64.modulus"
    by (rule mod_pos_pos_trivial[OF shifted_nonnegative shifted_below])
  have z_mod: "z mod Int64.modulus = z + Int64.modulus"
    using shifted_mod by simp
  have not_below_half: "\<not> z + Int64.modulus < Int64.half_modulus"
    using assms min_value Int64.half_modulus_modulus by linarith
  show ?thesis by (simp add: Int64.signed_repr_eq z_mod not_below_half)
qed

lemma bits_ofwords:
  assumes range: "0 \<le> i" "i < 64"
  shows "Make.testbit (ofwords high low) i =
    (if i < 32 then Make.testbit low i else Make.testbit high (i-32))"
proof -
  let ?high64 = "Make.repr (Make.unsigned high) :: compcert_int64"
  let ?low64 = "Make.repr (Make.unsigned low) :: compcert_int64"
  let ?shift = "Make.repr 32 :: compcert_int64"
  have int64_range: "0 \<le> i" "i < Int64.zwordsize"
    using range by (simp_all add: Int64.zwordsize_def)
  have shift_unsigned: "Make.unsigned ?shift = 32"
    by (simp add: Int64.unsigned_repr_eq Int64.modulus_def)
  have or_bit:
      "Make.testbit (Make.or (Make.shl ?high64 ?shift) ?low64) i =
       (Make.testbit (Make.shl ?high64 ?shift) i \<or> Make.testbit ?low64 i)"
    by (rule Int64.bits_or[OF int64_range])
  have shifted_bit:
      "Make.testbit (Make.shl ?high64 ?shift) i =
       (if i < 32 then False else Make.testbit ?high64 (i-32))"
    using Int64.bits_shl[OF int64_range, of ?high64 ?shift] shift_unsigned
    by simp
  show ?thesis
  proof (cases "i < 32")
    case True
    have int_range: "i < Int.zwordsize"
      using True by (simp add: Int.zwordsize_def)
    have low_bit: "Make.testbit ?low64 i = Make.testbit low i"
    proof -
      have repr_bit:
          "Make.testbit ?low64 i = Ztestbit (Make.unsigned low) i"
        by (rule Int64.testbit_repr[OF range(1) int64_range(2)])
      show ?thesis using repr_bit
        by (simp add: Int.testbit_def)
    qed
    show ?thesis unfolding ofwords_def
      using or_bit shifted_bit low_bit True by simp
  next
    case False
    let ?j = "i-32"
    have j_range: "0 \<le> ?j" "?j < 32" using range False by linarith+
    have high_bit: "Make.testbit ?high64 ?j = Make.testbit high ?j"
    proof -
      have j_int64: "?j < Int64.zwordsize"
        using j_range by (simp add: Int64.zwordsize_def)
      have repr_bit:
          "Make.testbit ?high64 ?j = Ztestbit (Make.unsigned high) ?j"
        by (rule Int64.testbit_repr[OF j_range(1) j_int64])
      show ?thesis using repr_bit by (simp add: Int.testbit_def)
    qed
    have low_raw_range:
        "0 \<le> Make.unsigned low \<and> Make.unsigned low < two_power_nat 32"
      using Int.unsigned_range[of low]
      by (simp add: Int.modulus_def two_power_nat_def)
    have low_raw_nonnegative: "0 \<le> Make.unsigned low" using low_raw_range by simp
    have low_raw_below: "Make.unsigned low < two_power_nat 32"
      using low_raw_range by simp
    have no_low_raw: "\<not> Ztestbit (Make.unsigned low) i"
      by (rule Zbits.Ztestbit_above[OF low_raw_nonnegative low_raw_below])
        (use False in simp)
    have low_repr_bit:
        "Make.testbit ?low64 i = Ztestbit (Make.unsigned low) i"
      by (rule Int64.testbit_repr[OF range(1) int64_range(2)])
    have no_low: "\<not> Make.testbit ?low64 i"
      using no_low_raw low_repr_bit by simp
    show ?thesis unfolding ofwords_def
      using or_bit shifted_bit high_bit no_low False by simp
  qed
qed

lemma lo_ofwords: "loword (ofwords high low) = low"
proof (rule Int.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int.zwordsize"
  have numeric_range: "i < 32" using range by (simp add: Int.zwordsize_def)
  have wide_range: "i < 64" using numeric_range by linarith
  show "Make.testbit (loword (ofwords high low)) i = Make.testbit low i"
    using bits_loword[OF range(1) numeric_range, of "ofwords high low"]
      bits_ofwords[OF range(1) wide_range, of high low] numeric_range by simp
qed

lemma hi_ofwords: "hiword (ofwords high low) = high"
proof (rule Int.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int.zwordsize"
  have numeric_range: "i < 32" using range by (simp add: Int.zwordsize_def)
  have wide_range: "i+32 < 64" using numeric_range by linarith
  show "Make.testbit (hiword (ofwords high low)) i = Make.testbit high i"
    using bits_hiword[OF range(1) numeric_range, of "ofwords high low"]
      bits_ofwords[of "i+32" high low] range wide_range
    by simp
qed

lemma ofwords_recompose: "ofwords (hiword n) (loword n) = n"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  have numeric_range: "i < 64" using range by (simp add: Int64.zwordsize_def)
  show "Make.testbit (ofwords (hiword n) (loword n)) i = Make.testbit n i"
  proof (cases "i < 32")
    case True
    have low: "Make.testbit (loword n) i = Make.testbit n i"
      by (rule bits_loword[OF range(1) True])
    show ?thesis using bits_ofwords[OF range(1) numeric_range] True low by simp
  next
    case False
    let ?j = "i-32"
    have j_range: "0 \<le> ?j" "?j < 32" using range numeric_range False by linarith+
    have high: "Make.testbit (hiword n) ?j = Make.testbit n (?j+32)"
      by (rule bits_hiword[OF j_range])
    show ?thesis using bits_ofwords[OF range(1) numeric_range] False high by simp
  qed
qed

lemma ofwords_add:
  "ofwords high low =
    (Make.repr (Make.unsigned high * two_p 32 + Make.unsigned low) :: compcert_int64)"
proof -
  have low_range: "0 \<le> Make.unsigned low" "Make.unsigned low < Int.modulus"
    using Int.unsigned_range[of low] by auto
  have low_below_power: "Make.unsigned low < two_p 32"
    using low_range by (simp add: Int.modulus_def two_p_def)
  have generic:
      "Make.or
        (Make.shl (wide_shift high) (Make.repr 32 :: compcert_int64))
        (wide_shift low) =
       (Make.repr
         (Make.unsigned (wide_shift high) * two_p 32 +
          Make.unsigned (wide_shift low)) :: compcert_int64)"
    by (rule Int64.shifted_or_is_add)
      (simp_all add: Int64.zwordsize_def low_below_power wide_shift_unsigned)
  have generic_value:
      "Make.or
        (Make.shl (wide_shift high) (Make.repr 32 :: compcert_int64))
        (wide_shift low) =
       (Make.repr (Make.unsigned high * two_p 32 + Make.unsigned low) ::
        compcert_int64)"
    using generic wide_shift_unsigned[of high] wide_shift_unsigned[of low] by simp
  have source_form:
      "ofwords high low =
       Make.or (Make.shl (wide_shift high) (Make.repr 32 :: compcert_int64))
        (wide_shift low)"
    by (simp add: ofwords_def wide_shift_def)
  show ?thesis using source_form generic_value by simp
qed

lemma ofwords_add':
  "Make.unsigned (ofwords high low) =
    Make.unsigned high * two_p 32 + Make.unsigned low"
proof -
  have high_range: "0 \<le> Make.unsigned high" "Make.unsigned high < Int.modulus"
    using Int.unsigned_range[of high] by auto
  have low_range: "0 \<le> Make.unsigned low" "Make.unsigned low < Int.modulus"
    using Int.unsigned_range[of low] by auto
  let ?value = "Make.unsigned high * two_p 32 + Make.unsigned low"
  have value_nonnegative: "0 \<le> ?value"
    using high_range low_range by (simp add: two_p_def)
  have value_upper: "?value \<le> Int64.max_unsigned"
    using high_range low_range
    by (simp add: Int.modulus_def Int64.max_unsigned_def
        Int64.modulus_def two_p_def; linarith)
  show ?thesis using ofwords_add[of high low]
    Int64.unsigned_repr[OF value_nonnegative value_upper] by simp
qed

lemma eqm_mul_2p32:
  assumes "Int.eqm a b"
  shows "Int64.eqm (a * two_p 32) (b * two_p 32)"
proof -
  from assms obtain k where equation: "a = b + k * Int.modulus"
    unfolding Int.eqm_def Zbits.eqmod_def by blast
  have modulus_product: "Int64.modulus = Int.modulus * two_p 32"
    by (simp add: Int64.modulus_def Int.modulus_def two_p_def power_add[symmetric])
  show ?thesis unfolding Int64.eqm_def Zbits.eqmod_def
  proof (intro exI[of _ k])
    show "a * two_p 32 = b * two_p 32 + k * Int64.modulus"
      using equation modulus_product by (simp add: algebra_simps)
  qed
qed

lemma ofwords_add'':
  "Make.signed 64 (ofwords high low) =
    Make.signed 32 high * two_p 32 + Make.unsigned low"
proof -
  let ?unsigned_value = "Make.unsigned high * two_p 32 + Make.unsigned low"
  let ?signed_value = "Make.signed 32 high * two_p 32 + Make.unsigned low"
  have related_high:
      "Int64.eqm (Make.signed 32 high * two_p 32)
        (Make.unsigned high * two_p 32)"
    by (rule eqm_mul_2p32[OF Int.eqm_signed_unsigned])
  have related_sum: "Int64.eqm ?signed_value ?unsigned_value"
    by (rule Int64.eqm_add[OF related_high Int64.eqm_refl])
  have repr_equal:
      "(Make.repr ?signed_value :: compcert_int64) = Make.repr ?unsigned_value"
    by (rule Int64.eqm_samerepr[OF related_sum])
  have high_range:
      "Int.min_signed \<le> Make.signed 32 high \<and>
       Make.signed 32 high \<le> Int.max_signed"
    by (rule Int.signed_range)
  have low_range:
      "0 \<le> Make.unsigned low \<and> Make.unsigned low < Int.modulus"
    by (rule Int.unsigned_range)
  have signed_bounds:
      "Int64.min_signed \<le> ?signed_value \<and> ?signed_value \<le> Int64.max_signed"
    using high_range low_range
    by (simp add: Int.min_signed_def Int.max_signed_def Int.half_modulus_def
        Int.modulus_def Int64.min_signed_def Int64.max_signed_def
        Int64.half_modulus_def Int64.modulus_def two_p_def; linarith)
  have signed_lower: "Int64.min_signed \<le> ?signed_value"
    using signed_bounds by simp
  have signed_upper: "?signed_value \<le> Int64.max_signed"
    using signed_bounds by simp
  have signed_exact:
      "Make.signed 64 (Make.repr ?signed_value :: compcert_int64) = ?signed_value"
    by (rule int64_signed_repr_exact[OF signed_lower signed_upper])
  show ?thesis using ofwords_add[of high low] repr_equal signed_exact by simp
qed

lemma decompose_bitwise_binop:
  assumes spec64:
      "\<And>x y i. 0 \<le> i \<Longrightarrow> i < 64 \<Longrightarrow>
        Make.testbit (f64 x y) i = f (Make.testbit x i) (Make.testbit y i)"
    and spec32:
      "\<And>x y i. 0 \<le> i \<Longrightarrow> i < 32 \<Longrightarrow>
        Make.testbit (f32 x y) i = f (Make.testbit x i) (Make.testbit y i)"
  shows "f64 (ofwords xh xl) (ofwords yh yl) =
    ofwords (f32 xh yh) (f32 xl yl)"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have lhs:
      "Make.testbit (f64 (ofwords xh xl) (ofwords yh yl)) i =
       f (Make.testbit (ofwords xh xl) i) (Make.testbit (ofwords yh yl) i)"
    by (rule spec64[OF numeric_range])
  have x_bits:
      "Make.testbit (ofwords xh xl) i =
       (if i < 32 then Make.testbit xl i else Make.testbit xh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have y_bits:
      "Make.testbit (ofwords yh yl) i =
       (if i < 32 then Make.testbit yl i else Make.testbit yh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have rhs:
      "Make.testbit (ofwords (f32 xh yh) (f32 xl yl)) i =
       (if i < 32 then Make.testbit (f32 xl yl) i
        else Make.testbit (f32 xh yh) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (f64 (ofwords xh xl) (ofwords yh yl)) i =
      Make.testbit (ofwords (f32 xh yh) (f32 xl yl)) i"
  proof (cases "i < 32")
    case True
    have low: "Make.testbit (f32 xl yl) i =
        f (Make.testbit xl i) (Make.testbit yl i)"
      by (rule spec32[OF range(1) True])
    show ?thesis using lhs x_bits y_bits rhs low True by simp
  next
    case False
    have high_range: "0 \<le> i-32" "i-32 < 32"
      using numeric_range False by linarith+
    have high: "Make.testbit (f32 xh yh) (i-32) =
        f (Make.testbit xh (i-32)) (Make.testbit yh (i-32))"
      by (rule spec32[OF high_range])
    show ?thesis using lhs x_bits y_bits rhs high False by simp
  qed
qed

lemma decompose_and:
  "Make.and (ofwords xh xl) (ofwords yh yl) =
    ofwords (Make.and xh yh) (Make.and xl yl)"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have lhs:
      "Make.testbit (Make.and (ofwords xh xl) (ofwords yh yl)) i =
       (Make.testbit (ofwords xh xl) i \<and> Make.testbit (ofwords yh yl) i)"
    by (rule Int64.bits_and[OF range])
  have x_bits:
      "Make.testbit (ofwords xh xl) i =
       (if i < 32 then Make.testbit xl i else Make.testbit xh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have y_bits:
      "Make.testbit (ofwords yh yl) i =
       (if i < 32 then Make.testbit yl i else Make.testbit yh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have rhs:
      "Make.testbit (ofwords (Make.and xh yh) (Make.and xl yl)) i =
       (if i < 32 then Make.testbit (Make.and xl yl) i
        else Make.testbit (Make.and xh yh) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (Make.and (ofwords xh xl) (ofwords yh yl)) i =
      Make.testbit (ofwords (Make.and xh yh) (Make.and xl yl)) i"
  proof (cases "i < 32")
    case True
    have low_range: "0 \<le> i" "i < Int.zwordsize"
      using range True by (simp_all add: Int.zwordsize_def)
    show ?thesis using lhs x_bits y_bits rhs Int.bits_and[OF low_range] True by simp
  next
    case False
    have high_nonnegative: "0 \<le> i-32" using False by linarith
    have high_below: "i-32 < 32" using numeric_range by linarith
    have high_range: "0 \<le> i-32" "i-32 < Int.zwordsize"
      using high_nonnegative high_below by (simp_all add: Int.zwordsize_def)
    show ?thesis using lhs x_bits y_bits rhs Int.bits_and[OF high_range] False by simp
  qed
qed

lemma decompose_or:
  "Make.or (ofwords xh xl) (ofwords yh yl) =
    ofwords (Make.or xh yh) (Make.or xl yl)"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have lhs:
      "Make.testbit (Make.or (ofwords xh xl) (ofwords yh yl)) i =
       (Make.testbit (ofwords xh xl) i \<or> Make.testbit (ofwords yh yl) i)"
    by (rule Int64.bits_or[OF range])
  have x_bits: "Make.testbit (ofwords xh xl) i =
      (if i < 32 then Make.testbit xl i else Make.testbit xh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have y_bits: "Make.testbit (ofwords yh yl) i =
      (if i < 32 then Make.testbit yl i else Make.testbit yh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have rhs: "Make.testbit (ofwords (Make.or xh yh) (Make.or xl yl)) i =
      (if i < 32 then Make.testbit (Make.or xl yl) i
       else Make.testbit (Make.or xh yh) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (Make.or (ofwords xh xl) (ofwords yh yl)) i =
      Make.testbit (ofwords (Make.or xh yh) (Make.or xl yl)) i"
  proof (cases "i < 32")
    case True
    have low_range: "0 \<le> i" "i < Int.zwordsize"
      using range True by (simp_all add: Int.zwordsize_def)
    show ?thesis using lhs x_bits y_bits rhs Int.bits_or[OF low_range] True by simp
  next
    case False
    have high_nonnegative: "0 \<le> i-32" using False by linarith
    have high_below: "i-32 < 32" using numeric_range by linarith
    have high_range: "0 \<le> i-32" "i-32 < Int.zwordsize"
      using high_nonnegative high_below by (simp_all add: Int.zwordsize_def)
    show ?thesis using lhs x_bits y_bits rhs Int.bits_or[OF high_range] False by simp
  qed
qed

lemma decompose_xor:
  "Make.xor (ofwords xh xl) (ofwords yh yl) =
    ofwords (Make.xor xh yh) (Make.xor xl yl)"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have lhs:
      "Make.testbit (Make.xor (ofwords xh xl) (ofwords yh yl)) i =
       (Make.testbit (ofwords xh xl) i \<noteq> Make.testbit (ofwords yh yl) i)"
    by (rule Int64.bits_xor[OF range])
  have x_bits: "Make.testbit (ofwords xh xl) i =
      (if i < 32 then Make.testbit xl i else Make.testbit xh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have y_bits: "Make.testbit (ofwords yh yl) i =
      (if i < 32 then Make.testbit yl i else Make.testbit yh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have rhs: "Make.testbit (ofwords (Make.xor xh yh) (Make.xor xl yl)) i =
      (if i < 32 then Make.testbit (Make.xor xl yl) i
       else Make.testbit (Make.xor xh yh) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (Make.xor (ofwords xh xl) (ofwords yh yl)) i =
      Make.testbit (ofwords (Make.xor xh yh) (Make.xor xl yl)) i"
  proof (cases "i < 32")
    case True
    have low_range: "0 \<le> i" "i < Int.zwordsize"
      using range True by (simp_all add: Int.zwordsize_def)
    show ?thesis using lhs x_bits y_bits rhs Int.bits_xor[OF low_range] True by simp
  next
    case False
    have high_nonnegative: "0 \<le> i-32" using False by linarith
    have high_below: "i-32 < 32" using numeric_range by linarith
    have high_range: "0 \<le> i-32" "i-32 < Int.zwordsize"
      using high_nonnegative high_below by (simp_all add: Int.zwordsize_def)
    show ?thesis using lhs x_bits y_bits rhs Int.bits_xor[OF high_range] False by simp
  qed
qed

lemma int_unsigned_sub_wordsize_right:
  assumes "32 \<le> Make.unsigned y" "Make.unsigned y < 64"
  shows "Make.unsigned (Make.sub y (Make.iwordsize 32::compcert_int32)) =
    Make.unsigned y - 32"
proof -
  have nonnegative: "0 \<le> Make.unsigned y - 32" using assms by linarith
  have upper: "Make.unsigned y - 32 \<le> Int.max_unsigned"
    using assms by (simp add: Int.max_unsigned_def Int.modulus_def; linarith)
  show ?thesis unfolding Int.sub_def using Int.unsigned_repr_wordsize
    Int.unsigned_repr[OF nonnegative upper]
    by (simp add: Int.zwordsize_def)
qed

lemma decompose_not:
  "Make.not (ofwords xh xl) = ofwords (Make.not xh) (Make.not xl)"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have lhs: "Make.testbit (Make.not (ofwords xh xl)) i =
      (\<not> Make.testbit (ofwords xh xl) i)"
    by (rule Int64.bits_not[OF range])
  have source:
      "Make.testbit (ofwords xh xl) i =
       (if i < 32 then Make.testbit xl i else Make.testbit xh (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have target:
      "Make.testbit (ofwords (Make.not xh) (Make.not xl)) i =
       (if i < 32 then Make.testbit (Make.not xl) i
        else Make.testbit (Make.not xh) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (Make.not (ofwords xh xl)) i =
      Make.testbit (ofwords (Make.not xh) (Make.not xl)) i"
  proof (cases "i < 32")
    case True
    have low_range: "0 \<le> i" "i < Int.zwordsize"
      using range True by (simp_all add: Int.zwordsize_def)
    have low: "Make.testbit (Make.not xl) i = (\<not> Make.testbit xl i)"
      by (rule Int.bits_not[OF low_range])
    show ?thesis using lhs source target low True by simp
  next
    case False
    have high_range: "0 \<le> i-32" "i-32 < 32"
      using numeric_range False by linarith+
    have high_locale_range: "0 \<le> i-32" "i-32 < Int.zwordsize"
      using high_range by (simp_all add: Int.zwordsize_def)
    have high: "Make.testbit (Make.not xh) (i-32) =
        (\<not> Make.testbit xh (i-32))"
      by (rule Int.bits_not[OF high_locale_range])
    show ?thesis using lhs source target high False by simp
  qed
qed

lemma decompose_shl_1:
  assumes shift: "0 \<le> Make.unsigned y" "Make.unsigned y < 32"
  shows "shl' (ofwords xh xl) y =
    ofwords
      (Make.or (Make.shl xh y)
        (Make.shru xl (Make.sub (Make.iwordsize 32) y)))
      (Make.shl xl y)"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  let ?s = "Make.unsigned y"
  let ?r = "Make.sub (Make.iwordsize 32::compcert_int32) y"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have y_ltu: "Make.ltu y (Make.iwordsize 32::compcert_int32)"
    using shift by (simp add: Int.ltu_def Int.unsigned_repr_wordsize Int.zwordsize_def)
  have reverse_shift: "Make.unsigned ?r = 32 - ?s"
    using Int.unsigned_iwordsize_sub[OF y_ltu]
    by (simp add: Int.zwordsize_def)
  have lhs:
      "Make.testbit (shl' (ofwords xh xl) y) i =
       (if i < ?s then False else Make.testbit (ofwords xh xl) (i-?s))"
    by (rule bits_shl'[OF numeric_range])
  have target:
      "Make.testbit
        (ofwords (Make.or (Make.shl xh y) (Make.shru xl ?r))
          (Make.shl xl y)) i =
       (if i < 32 then Make.testbit (Make.shl xl y) i
        else Make.testbit (Make.or (Make.shl xh y) (Make.shru xl ?r)) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (shl' (ofwords xh xl) y) i =
      Make.testbit
        (ofwords (Make.or (Make.shl xh y) (Make.shru xl ?r))
          (Make.shl xl y)) i"
  proof (cases "i < 32")
    case True
    have low_half: "i < 32" using True .
    have i32: "i < Int.zwordsize" using True by (simp add: Int.zwordsize_def)
    have low_shift:
        "Make.testbit (Make.shl xl y) i =
         (if i < ?s then False else Make.testbit xl (i-?s))"
      by (rule Int.bits_shl[OF range(1) i32])
    show ?thesis
    proof (cases "i < ?s")
      case True
      show ?thesis using lhs target low_shift low_half True by simp
    next
      case False
      have source_range: "0 \<le> i-?s" "i-?s < 64"
        using range shift low_half False by linarith+
      have source:
          "Make.testbit (ofwords xh xl) (i-?s) = Make.testbit xl (i-?s)"
        using bits_ofwords[OF source_range] low_half shift False by simp
      show ?thesis using lhs target low_shift source low_half False by simp
    qed
  next
    case False
    have high_half: "\<not> i < 32" using False .
    let ?j = "i-32"
    have j_range: "0 \<le> ?j" "?j < Int.zwordsize"
      using numeric_range False by (simp_all add: Int.zwordsize_def)
    have high_or:
        "Make.testbit (Make.or (Make.shl xh y) (Make.shru xl ?r)) ?j =
         (Make.testbit (Make.shl xh y) ?j \<or> Make.testbit (Make.shru xl ?r) ?j)"
      by (rule Int.bits_or[OF j_range])
    have high_shift:
        "Make.testbit (Make.shl xh y) ?j =
         (if ?j < ?s then False else Make.testbit xh (?j-?s))"
      by (rule Int.bits_shl[OF j_range])
    have low_carry:
        "Make.testbit (Make.shru xl ?r) ?j =
         (if ?j + Make.unsigned ?r < 32
          then Make.testbit xl (?j + Make.unsigned ?r) else False)"
      using Int.bits_shru[OF j_range, of xl ?r]
      by (simp add: Int.zwordsize_def)
    have lhs_not_low: "\<not> i < ?s" using high_half shift by linarith
    have source_range: "0 \<le> i-?s" "i-?s < 64"
      using numeric_range shift lhs_not_low by linarith+
    show ?thesis
    proof (cases "i-?s < 32")
      case True
      have source:
          "Make.testbit (ofwords xh xl) (i-?s) = Make.testbit xl (i-?s)"
        using bits_ofwords[OF source_range] True by simp
      show ?thesis
        using lhs target high_or high_shift low_carry source reverse_shift
          high_half True shift
        by simp
    next
      case False
      have source:
          "Make.testbit (ofwords xh xl) (i-?s) = Make.testbit xh (i-?s-32)"
        using bits_ofwords[OF source_range] False by simp
      have index_equal: "i-?s-32 = i-32-?s" by linarith
      show ?thesis
        using lhs target high_or high_shift low_carry source reverse_shift
          high_half False shift index_equal
        by simp
    qed
  qed
qed

lemma decompose_shl_2:
  assumes shift: "32 \<le> Make.unsigned y" "Make.unsigned y < 64"
  shows "shl' (ofwords xh xl) y =
    ofwords (Make.shl xl (Make.sub y (Make.iwordsize 32))) Make.zero"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  let ?s = "Make.unsigned y"
  let ?r = "Make.sub y (Make.iwordsize 32::compcert_int32)"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have reduced_shift: "Make.unsigned ?r = ?s - 32"
    by (rule int_unsigned_sub_wordsize_right[OF shift])
  have lhs:
      "Make.testbit (shl' (ofwords xh xl) y) i =
       (if i < ?s then False else Make.testbit (ofwords xh xl) (i-?s))"
    by (rule bits_shl'[OF numeric_range])
  have target:
      "Make.testbit (ofwords (Make.shl xl ?r) Make.zero) i =
       (if i < 32 then Make.testbit (Make.zero::compcert_int32) i
        else Make.testbit (Make.shl xl ?r) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (shl' (ofwords xh xl) y) i =
      Make.testbit (ofwords (Make.shl xl ?r) Make.zero) i"
  proof (cases "i < 32")
    case True
    have below_shift: "i < ?s" using True shift by linarith
    show ?thesis using lhs target True below_shift Int.bits_zero[of i] by simp
  next
    case False
    have high_half: "\<not> i < 32" using False .
    let ?j = "i-32"
    have j_range: "0 \<le> ?j" "?j < Int.zwordsize"
      using numeric_range False by (simp_all add: Int.zwordsize_def)
    have high_shift:
        "Make.testbit (Make.shl xl ?r) ?j =
         (if ?j < Make.unsigned ?r then False
          else Make.testbit xl (?j-Make.unsigned ?r))"
      by (rule Int.bits_shl[OF j_range])
    show ?thesis
    proof (cases "i < ?s")
      case True
      have j_below: "?j < Make.unsigned ?r"
        using True reduced_shift by linarith
      show ?thesis using lhs target high_shift high_half True j_below by simp
    next
      case False
      have source_range: "0 \<le> i-?s" "i-?s < 64"
        using numeric_range shift False by linarith+
      have source_low: "i-?s < 32" using numeric_range shift by linarith
      have source:
          "Make.testbit (ofwords xh xl) (i-?s) = Make.testbit xl (i-?s)"
        using bits_ofwords[OF source_range] source_low by simp
      have j_not_below: "\<not> ?j < Make.unsigned ?r"
        using False reduced_shift by linarith
      have index_equal: "?j-Make.unsigned ?r = i-?s"
        using reduced_shift by linarith
      show ?thesis
        using lhs target high_shift source high_half False j_not_below index_equal
        by simp
    qed
  qed
qed

lemma decompose_shru_1:
  assumes shift: "0 \<le> Make.unsigned y" "Make.unsigned y < 32"
  shows "shru' (ofwords xh xl) y =
    ofwords (Make.shru xh y)
      (Make.or (Make.shru xl y)
        (Make.shl xh (Make.sub (Make.iwordsize 32) y)))"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  let ?s = "Make.unsigned y"
  let ?r = "Make.sub (Make.iwordsize 32::compcert_int32) y"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have y_ltu: "Make.ltu y (Make.iwordsize 32::compcert_int32)"
    using shift by (simp add: Int.ltu_def Int.unsigned_repr_wordsize Int.zwordsize_def)
  have reverse_shift: "Make.unsigned ?r = 32 - ?s"
    using Int.unsigned_iwordsize_sub[OF y_ltu]
    by (simp add: Int.zwordsize_def)
  have lhs:
      "Make.testbit (shru' (ofwords xh xl) y) i =
       (if i+?s < 64 then Make.testbit (ofwords xh xl) (i+?s) else False)"
    by (rule bits_shru'[OF numeric_range])
  have target:
      "Make.testbit
        (ofwords (Make.shru xh y)
          (Make.or (Make.shru xl y) (Make.shl xh ?r))) i =
       (if i < 32
        then Make.testbit (Make.or (Make.shru xl y) (Make.shl xh ?r)) i
        else Make.testbit (Make.shru xh y) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (shru' (ofwords xh xl) y) i =
      Make.testbit
        (ofwords (Make.shru xh y)
          (Make.or (Make.shru xl y) (Make.shl xh ?r))) i"
  proof (cases "i < 32")
    case True
    have low_half: "i < 32" using True .
    have i_range: "0 \<le> i" "i < Int.zwordsize"
      using range low_half by (simp_all add: Int.zwordsize_def)
    have source_in: "i+?s < 64" using low_half shift by linarith
    have source_range: "0 \<le> i+?s" "i+?s < 64"
      using range shift source_in by linarith+
    have low_or:
        "Make.testbit (Make.or (Make.shru xl y) (Make.shl xh ?r)) i =
         (Make.testbit (Make.shru xl y) i \<or> Make.testbit (Make.shl xh ?r) i)"
      by (rule Int.bits_or[OF i_range])
    have low_shift:
        "Make.testbit (Make.shru xl y) i =
         (if i+?s < 32 then Make.testbit xl (i+?s) else False)"
      using Int.bits_shru[OF i_range, of xl y]
      by (simp add: Int.zwordsize_def)
    have high_carry:
        "Make.testbit (Make.shl xh ?r) i =
         (if i < Make.unsigned ?r then False
          else Make.testbit xh (i-Make.unsigned ?r))"
      by (rule Int.bits_shl[OF i_range])
    show ?thesis
    proof (cases "i+?s < 32")
      case True
      have source:
          "Make.testbit (ofwords xh xl) (i+?s) = Make.testbit xl (i+?s)"
        using bits_ofwords[OF source_range] True by simp
      have carry_absent: "i < Make.unsigned ?r"
        using True reverse_shift by linarith
      show ?thesis
        using lhs target low_or low_shift high_carry source low_half source_in
          True carry_absent by simp
    next
      case False
      have source:
          "Make.testbit (ofwords xh xl) (i+?s) = Make.testbit xh (i+?s-32)"
        using bits_ofwords[OF source_range] False by simp
      have carry_present: "\<not> i < Make.unsigned ?r"
        using False reverse_shift by linarith
      have index_equal: "i-Make.unsigned ?r = i+?s-32"
        using reverse_shift by linarith
      show ?thesis
        using lhs target low_or low_shift high_carry source low_half source_in
          False carry_present index_equal by simp
    qed
  next
    case False
    have high_half: "\<not> i < 32" using False .
    let ?j = "i-32"
    have j_range: "0 \<le> ?j" "?j < Int.zwordsize"
      using numeric_range high_half by (simp_all add: Int.zwordsize_def)
    have high_shift:
        "Make.testbit (Make.shru xh y) ?j =
         (if ?j+?s < 32 then Make.testbit xh (?j+?s) else False)"
      using Int.bits_shru[OF j_range, of xh y]
      by (simp add: Int.zwordsize_def)
    show ?thesis
    proof (cases "i+?s < 64")
      case True
      have source_range: "0 \<le> i+?s" "i+?s < 64"
        using range shift True by linarith+
      have source_high: "\<not> i+?s < 32" using high_half shift by linarith
      have source:
          "Make.testbit (ofwords xh xl) (i+?s) = Make.testbit xh (i+?s-32)"
        using bits_ofwords[OF source_range] source_high by simp
      have high_in: "?j+?s < 32" using True by linarith
      have index_equal: "?j+?s = i+?s-32" by linarith
      show ?thesis
        using lhs target high_shift source high_half True high_in index_equal by simp
    next
      case False
      have high_out: "\<not> ?j+?s < 32" using False by linarith
      show ?thesis using lhs target high_shift high_half False high_out by simp
    qed
  qed
qed

lemma decompose_shru_2:
  assumes shift: "32 \<le> Make.unsigned y" "Make.unsigned y < 64"
  shows "shru' (ofwords xh xl) y =
    ofwords Make.zero (Make.shru xh (Make.sub y (Make.iwordsize 32)))"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  let ?s = "Make.unsigned y"
  let ?r = "Make.sub y (Make.iwordsize 32::compcert_int32)"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have reduced_shift: "Make.unsigned ?r = ?s - 32"
    by (rule int_unsigned_sub_wordsize_right[OF shift])
  have lhs:
      "Make.testbit (shru' (ofwords xh xl) y) i =
       (if i+?s < 64 then Make.testbit (ofwords xh xl) (i+?s) else False)"
    by (rule bits_shru'[OF numeric_range])
  have target:
      "Make.testbit (ofwords Make.zero (Make.shru xh ?r)) i =
       (if i < 32 then Make.testbit (Make.shru xh ?r) i
        else Make.testbit (Make.zero::compcert_int32) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (shru' (ofwords xh xl) y) i =
      Make.testbit (ofwords Make.zero (Make.shru xh ?r)) i"
  proof (cases "i < 32")
    case True
    have low_half: "i < 32" using True .
    have i_range: "0 \<le> i" "i < Int.zwordsize"
      using range True by (simp_all add: Int.zwordsize_def)
    have shifted:
        "Make.testbit (Make.shru xh ?r) i =
         (if i+Make.unsigned ?r < 32
          then Make.testbit xh (i+Make.unsigned ?r) else False)"
      using Int.bits_shru[OF i_range, of xh ?r]
      by (simp add: Int.zwordsize_def)
    show ?thesis
    proof (cases "i+?s < 64")
      case True
      have source_range: "0 \<le> i+?s" "i+?s < 64"
        using range shift True by linarith+
      have source_high: "\<not> i+?s < 32" using shift range by linarith
      have source:
          "Make.testbit (ofwords xh xl) (i+?s) = Make.testbit xh (i+?s-32)"
        using bits_ofwords[OF source_range] source_high by simp
      have shifted_in_range: "i+Make.unsigned ?r < 32"
        using True reduced_shift by linarith
      have index_equal: "i+Make.unsigned ?r = i+?s-32"
        using reduced_shift by linarith
      show ?thesis
        using lhs target shifted source low_half True shifted_in_range index_equal
        by simp
    next
      case False
      have shifted_out: "\<not> i+Make.unsigned ?r < 32"
        using False reduced_shift by linarith
      show ?thesis using lhs target shifted low_half False shifted_out by simp
    qed
  next
    case False
    have source_out: "\<not> i+?s < 64" using False shift by linarith
    show ?thesis using lhs target False source_out Int.bits_zero[of "i-32"] by simp
  qed
qed

lemma decompose_shr_1:
  assumes shift: "0 \<le> Make.unsigned y" "Make.unsigned y < 32"
  shows "shr' (ofwords xh xl) y =
    ofwords (Make.shr 32 xh y)
      (Make.or (Make.shru xl y)
        (Make.shl xh (Make.sub (Make.iwordsize 32) y)))"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  let ?s = "Make.unsigned y"
  let ?r = "Make.sub (Make.iwordsize 32::compcert_int32) y"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have y_ltu: "Make.ltu y (Make.iwordsize 32::compcert_int32)"
    using shift by (simp add: Int.ltu_def Int.unsigned_repr_wordsize Int.zwordsize_def)
  have reverse_shift: "Make.unsigned ?r = 32 - ?s"
    using Int.unsigned_iwordsize_sub[OF y_ltu]
    by (simp add: Int.zwordsize_def)
  have lhs:
      "Make.testbit (shr' (ofwords xh xl) y) i =
       Make.testbit (ofwords xh xl) (if i+?s < 64 then i+?s else 63)"
    by (rule bits_shr'[OF numeric_range])
  have target:
      "Make.testbit
        (ofwords (Make.shr 32 xh y)
          (Make.or (Make.shru xl y) (Make.shl xh ?r))) i =
       (if i < 32
        then Make.testbit (Make.or (Make.shru xl y) (Make.shl xh ?r)) i
        else Make.testbit (Make.shr 32 xh y) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  show "Make.testbit (shr' (ofwords xh xl) y) i =
      Make.testbit
        (ofwords (Make.shr 32 xh y)
          (Make.or (Make.shru xl y) (Make.shl xh ?r))) i"
  proof (cases "i < 32")
    case True
    have low_half: "i < 32" using True .
    have i_range: "0 \<le> i" "i < Int.zwordsize"
      using range low_half by (simp_all add: Int.zwordsize_def)
    have source_in: "i+?s < 64" using low_half shift by linarith
    have source_range: "0 \<le> i+?s" "i+?s < 64"
      using range shift source_in by linarith+
    have low_or:
        "Make.testbit (Make.or (Make.shru xl y) (Make.shl xh ?r)) i =
         (Make.testbit (Make.shru xl y) i \<or> Make.testbit (Make.shl xh ?r) i)"
      by (rule Int.bits_or[OF i_range])
    have low_shift:
        "Make.testbit (Make.shru xl y) i =
         (if i+?s < 32 then Make.testbit xl (i+?s) else False)"
      using Int.bits_shru[OF i_range, of xl y]
      by (simp add: Int.zwordsize_def)
    have high_carry:
        "Make.testbit (Make.shl xh ?r) i =
         (if i < Make.unsigned ?r then False
          else Make.testbit xh (i-Make.unsigned ?r))"
      by (rule Int.bits_shl[OF i_range])
    show ?thesis
    proof (cases "i+?s < 32")
      case True
      have source:
          "Make.testbit (ofwords xh xl) (i+?s) = Make.testbit xl (i+?s)"
        using bits_ofwords[OF source_range] True by simp
      have carry_absent: "i < Make.unsigned ?r"
        using True reverse_shift by linarith
      show ?thesis
        using lhs target low_or low_shift high_carry source low_half source_in
          True carry_absent by simp
    next
      case False
      have source:
          "Make.testbit (ofwords xh xl) (i+?s) = Make.testbit xh (i+?s-32)"
        using bits_ofwords[OF source_range] False by simp
      have carry_present: "\<not> i < Make.unsigned ?r"
        using False reverse_shift by linarith
      have index_equal: "i-Make.unsigned ?r = i+?s-32"
        using reverse_shift by linarith
      show ?thesis
        using lhs target low_or low_shift high_carry source low_half source_in
          False carry_present index_equal by simp
    qed
  next
    case False
    have high_half: "\<not> i < 32" using False .
    let ?j = "i-32"
    have j_range: "0 \<le> ?j" "?j < Int.zwordsize"
      using numeric_range high_half by (simp_all add: Int.zwordsize_def)
    have high_shift:
        "Make.testbit (Make.shr 32 xh y) ?j =
         Make.testbit xh (if ?j+?s < 32 then ?j+?s else 31)"
      using Int.bits_shr[OF j_range, of xh y]
      by (simp add: Int.zwordsize_def)
    show ?thesis
    proof (cases "i+?s < 64")
      case True
      have source_range: "0 \<le> i+?s" "i+?s < 64"
        using range shift True by linarith+
      have source_high: "\<not> i+?s < 32" using high_half shift by linarith
      have source:
          "Make.testbit (ofwords xh xl) (i+?s) = Make.testbit xh (i+?s-32)"
        using bits_ofwords[OF source_range] source_high by simp
      have high_in: "?j+?s < 32" using True by linarith
      have index_equal: "?j+?s = i+?s-32" by linarith
      show ?thesis
        using lhs target high_shift source high_half True high_in index_equal by simp
    next
      case False
      have high_out: "\<not> ?j+?s < 32" using False by linarith
      have sign_range: "0 \<le> (63::int)" "(63::int) < 64" by simp_all
      have sign:
          "Make.testbit (ofwords xh xl) 63 = Make.testbit xh 31"
        using bits_ofwords[OF sign_range] by simp
      show ?thesis
        using lhs target high_shift sign high_half False high_out by simp
    qed
  qed
qed

lemma int_add_unsigned_eqm:
  "Int.eqm (Make.unsigned (a::compcert_int32) + Make.unsigned b)
    (Make.unsigned (Make.add a b))"
  unfolding Int.add_def by (rule Int.eqm_unsigned_repr)

lemma decompose_shr_2:
  assumes shift: "32 \<le> Make.unsigned y" "Make.unsigned y < 64"
  shows "shr' (ofwords xh xl) y =
    ofwords
      (Make.shr 32 xh (Make.sub (Make.iwordsize 32) Make.one))
      (Make.shr 32 xh (Make.sub y (Make.iwordsize 32)))"
proof (rule Int64.same_bits_eq)
  fix i
  assume range: "0 \<le> i" "i < Int64.zwordsize"
  let ?s = "Make.unsigned y"
  let ?r = "Make.sub y (Make.iwordsize 32::compcert_int32)"
  let ?q = "Make.sub (Make.iwordsize 32::compcert_int32) Make.one"
  have numeric_range: "0 \<le> i" "i < 64"
    using range by (simp_all add: Int64.zwordsize_def)
  have reduced_shift: "Make.unsigned ?r = ?s - 32"
    by (rule int_unsigned_sub_wordsize_right[OF shift])
  have one_ltu: "Make.ltu (Make.one::compcert_int32) (Make.iwordsize 32)"
    by (simp add: Int.ltu_def Int.unsigned_one Int.unsigned_repr_wordsize
        Int.zwordsize_def)
  have sign_shift: "Make.unsigned ?q = 31"
    using Int.unsigned_iwordsize_sub[OF one_ltu]
    by (simp add: Int.zwordsize_def Int.unsigned_one)
  have lhs:
      "Make.testbit (shr' (ofwords xh xl) y) i =
       Make.testbit (ofwords xh xl) (if i+?s < 64 then i+?s else 63)"
    by (rule bits_shr'[OF numeric_range])
  have target:
      "Make.testbit
        (ofwords (Make.shr 32 xh ?q) (Make.shr 32 xh ?r)) i =
       (if i < 32 then Make.testbit (Make.shr 32 xh ?r) i
        else Make.testbit (Make.shr 32 xh ?q) (i-32))"
    by (rule bits_ofwords[OF numeric_range])
  have sign_range: "0 \<le> (63::int)" "(63::int) < 64" by simp_all
  have source_sign:
      "Make.testbit (ofwords xh xl) 63 = Make.testbit xh 31"
    using bits_ofwords[OF sign_range] by simp
  show "Make.testbit (shr' (ofwords xh xl) y) i =
      Make.testbit (ofwords (Make.shr 32 xh ?q) (Make.shr 32 xh ?r)) i"
  proof (cases "i < 32")
    case True
    have low_half: "i < 32" using True .
    have i_range: "0 \<le> i" "i < Int.zwordsize"
      using range low_half by (simp_all add: Int.zwordsize_def)
    have low_shift:
        "Make.testbit (Make.shr 32 xh ?r) i =
         Make.testbit xh
          (if i+Make.unsigned ?r < 32 then i+Make.unsigned ?r else 31)"
      using Int.bits_shr[OF i_range, of xh ?r]
      by (simp add: Int.zwordsize_def)
    show ?thesis
    proof (cases "i+?s < 64")
      case True
      have source_range: "0 \<le> i+?s" "i+?s < 64"
        using range shift True by linarith+
      have source_high: "\<not> i+?s < 32" using shift range by linarith
      have source:
          "Make.testbit (ofwords xh xl) (i+?s) = Make.testbit xh (i+?s-32)"
        using bits_ofwords[OF source_range] source_high by simp
      have low_in: "i+Make.unsigned ?r < 32"
        using True reduced_shift by linarith
      have index_equal: "i+Make.unsigned ?r = i+?s-32"
        using reduced_shift by linarith
      show ?thesis
        using lhs target low_shift source low_half True low_in index_equal by simp
    next
      case False
      have low_out: "\<not> i+Make.unsigned ?r < 32"
        using False reduced_shift by linarith
      show ?thesis
        using lhs target low_shift source_sign low_half False low_out by simp
    qed
  next
    case False
    have high_half: "\<not> i < 32" using False .
    let ?j = "i-32"
    have j_range: "0 \<le> ?j" "?j < Int.zwordsize"
      using numeric_range high_half by (simp_all add: Int.zwordsize_def)
    have high_shift:
        "Make.testbit (Make.shr 32 xh ?q) ?j =
         Make.testbit xh
          (if ?j+Make.unsigned ?q < 32 then ?j+Make.unsigned ?q else 31)"
      using Int.bits_shr[OF j_range, of xh ?q]
      by (simp add: Int.zwordsize_def)
    have source_out: "\<not> i+?s < 64" using high_half shift by linarith
    have high_is_sign:
        "Make.testbit (Make.shr 32 xh ?q) ?j = Make.testbit xh 31"
      using high_shift sign_shift j_range by (cases "?j = 0"; simp; linarith)
    show ?thesis
      using lhs target source_sign high_half source_out high_is_sign by simp
  qed
qed

lemma int_sub_unsigned_eqm:
  "Int.eqm (Make.unsigned (a::compcert_int32) - Make.unsigned b)
    (Make.unsigned (Make.sub a b))"
  unfolding Int.sub_def by (rule Int.eqm_unsigned_repr)

lemma decompose_add:
  "Make.add (ofwords xh xl) (ofwords yh yl) =
    ofwords
      (Make.add (Make.add xh yh) (Make.add_carry 32 xl yl Make.zero))
      (Make.add xl yl)"
proof -
  let ?P = "two_p 32"
  let ?XH = "Make.unsigned xh"
  let ?XL = "Make.unsigned xl"
  let ?YH = "Make.unsigned yh"
  let ?YL = "Make.unsigned yl"
  let ?carry = "Make.add_carry 32 xl yl Make.zero"
  let ?high = "Make.add (Make.add xh yh) ?carry"
  let ?low = "Make.add xl yl"
  have low_value:
      "Make.unsigned ?low = ?XL + ?YL - Make.unsigned ?carry * Int.modulus"
    by (rule Int.unsigned_add_carry)
  have first_high:
      "Int.eqm (?XH + ?YH) (Make.unsigned (Make.add xh yh))"
    by (rule int_add_unsigned_eqm)
  have high_with_carry:
      "Int.eqm (?XH + ?YH + Make.unsigned ?carry) (Make.unsigned ?high)"
  proof -
    have added:
        "Int.eqm ((?XH + ?YH) + Make.unsigned ?carry)
          (Make.unsigned (Make.add xh yh) + Make.unsigned ?carry)"
      by (rule Int.eqm_add[OF first_high Int.eqm_refl])
    have normalized:
        "Int.eqm (Make.unsigned (Make.add xh yh) + Make.unsigned ?carry)
          (Make.unsigned ?high)"
      by (rule int_add_unsigned_eqm)
    show ?thesis by (rule Int.eqm_trans[OF added normalized])
  qed
  have high_adjusted:
      "Int.eqm (?XH + ?YH) (Make.unsigned ?high - Make.unsigned ?carry)"
  proof -
    have subtracted:
        "Int.eqm
          ((?XH + ?YH + Make.unsigned ?carry) - Make.unsigned ?carry)
          (Make.unsigned ?high - Make.unsigned ?carry)"
      by (rule Int.eqm_sub[OF high_with_carry Int.eqm_refl])
    show ?thesis using subtracted by simp
  qed
  have lifted:
      "Int64.eqm ((?XH + ?YH) * ?P)
        ((Make.unsigned ?high - Make.unsigned ?carry) * ?P)"
    by (rule eqm_mul_2p32[OF high_adjusted])
  have combined:
      "Int64.eqm
        ((?XH + ?YH) * ?P + (?XL + ?YL))
        ((Make.unsigned ?high - Make.unsigned ?carry) * ?P + (?XL + ?YL))"
    by (rule Int64.eqm_add[OF lifted Int64.eqm_refl])
  have modulus_power: "Int.modulus = ?P"
    by (simp add: Int.modulus_def two_p_def)
  have target_raw:
      "Make.unsigned ?high * ?P + Make.unsigned ?low =
       (Make.unsigned ?high - Make.unsigned ?carry) * ?P + (?XL + ?YL)"
    using low_value modulus_power by (simp add: algebra_simps)
  have source_raw:
      "(?XH * ?P + ?XL) + (?YH * ?P + ?YL) =
       (?XH + ?YH) * ?P + (?XL + ?YL)"
    by (simp add: algebra_simps)
  have source_related:
      "Int64.eqm
        ((?XH * ?P + ?XL) + (?YH * ?P + ?YL))
        ((?XH + ?YH) * ?P + (?XL + ?YL))"
    by (rule Int64.eqm_refl2[OF source_raw])
  have target_related:
      "Int64.eqm
        ((Make.unsigned ?high - Make.unsigned ?carry) * ?P + (?XL + ?YL))
        (Make.unsigned ?high * ?P + Make.unsigned ?low)"
    by (rule Int64.eqm_refl2[OF sym[OF target_raw]])
  have raw_related:
      "Int64.eqm
        ((?XH * ?P + ?XL) + (?YH * ?P + ?YL))
        (Make.unsigned ?high * ?P + Make.unsigned ?low)"
    by (rule Int64.eqm_trans[OF source_related],
        rule Int64.eqm_trans[OF combined target_related])
  have represented:
      "(Make.repr ((?XH * ?P + ?XL) + (?YH * ?P + ?YL)) :: compcert_int64) =
       Make.repr (Make.unsigned ?high * ?P + Make.unsigned ?low)"
    by (rule Int64.eqm_samerepr[OF raw_related])
  have left_form:
      "Make.add (ofwords xh xl) (ofwords yh yl) =
       (Make.repr ((?XH * ?P + ?XL) + (?YH * ?P + ?YL)) :: compcert_int64)"
    unfolding Int64.add_def using ofwords_add'[of xh xl] ofwords_add'[of yh yl]
    by simp
  have right_form:
      "ofwords ?high ?low =
       (Make.repr (Make.unsigned ?high * ?P + Make.unsigned ?low) :: compcert_int64)"
    by (rule ofwords_add)
  show ?thesis using left_form right_form represented by simp
qed

lemma decompose_sub:
  "Make.sub (ofwords xh xl) (ofwords yh yl) =
    ofwords
      (Make.sub (Make.sub xh yh) (Make.sub_borrow xl yl Make.zero))
      (Make.sub xl yl)"
proof -
  let ?P = "two_p 32"
  let ?XH = "Make.unsigned xh"
  let ?XL = "Make.unsigned xl"
  let ?YH = "Make.unsigned yh"
  let ?YL = "Make.unsigned yl"
  let ?borrow = "Make.sub_borrow xl yl Make.zero"
  let ?high = "Make.sub (Make.sub xh yh) ?borrow"
  let ?low = "Make.sub xl yl"
  have low_value:
      "Make.unsigned ?low = ?XL - ?YL + Make.unsigned ?borrow * Int.modulus"
    by (rule Int.unsigned_sub_borrow)
  have first_high:
      "Int.eqm (?XH - ?YH) (Make.unsigned (Make.sub xh yh))"
    by (rule int_sub_unsigned_eqm)
  have high_without_borrow:
      "Int.eqm (?XH - ?YH - Make.unsigned ?borrow) (Make.unsigned ?high)"
  proof -
    have subtracted:
        "Int.eqm
          ((?XH - ?YH) - Make.unsigned ?borrow)
          (Make.unsigned (Make.sub xh yh) - Make.unsigned ?borrow)"
      by (rule Int.eqm_sub[OF first_high Int.eqm_refl])
    have normalized:
        "Int.eqm (Make.unsigned (Make.sub xh yh) - Make.unsigned ?borrow)
          (Make.unsigned ?high)"
      by (rule int_sub_unsigned_eqm)
    show ?thesis by (rule Int.eqm_trans[OF subtracted normalized])
  qed
  have high_adjusted:
      "Int.eqm (?XH - ?YH) (Make.unsigned ?high + Make.unsigned ?borrow)"
  proof -
    have added:
        "Int.eqm
          ((?XH - ?YH - Make.unsigned ?borrow) + Make.unsigned ?borrow)
          (Make.unsigned ?high + Make.unsigned ?borrow)"
      by (rule Int.eqm_add[OF high_without_borrow Int.eqm_refl])
    show ?thesis using added by simp
  qed
  have lifted:
      "Int64.eqm ((?XH - ?YH) * ?P)
        ((Make.unsigned ?high + Make.unsigned ?borrow) * ?P)"
    by (rule eqm_mul_2p32[OF high_adjusted])
  have combined:
      "Int64.eqm
        ((?XH - ?YH) * ?P + (?XL - ?YL))
        ((Make.unsigned ?high + Make.unsigned ?borrow) * ?P + (?XL - ?YL))"
    by (rule Int64.eqm_add[OF lifted Int64.eqm_refl])
  have modulus_power: "Int.modulus = ?P"
    by (simp add: Int.modulus_def two_p_def)
  have target_raw:
      "Make.unsigned ?high * ?P + Make.unsigned ?low =
       (Make.unsigned ?high + Make.unsigned ?borrow) * ?P + (?XL - ?YL)"
    using low_value modulus_power by (simp add: algebra_simps)
  have source_raw:
      "(?XH * ?P + ?XL) - (?YH * ?P + ?YL) =
       (?XH - ?YH) * ?P + (?XL - ?YL)"
    by (simp add: algebra_simps)
  have source_related:
      "Int64.eqm
        ((?XH * ?P + ?XL) - (?YH * ?P + ?YL))
        ((?XH - ?YH) * ?P + (?XL - ?YL))"
    by (rule Int64.eqm_refl2[OF source_raw])
  have target_related:
      "Int64.eqm
        ((Make.unsigned ?high + Make.unsigned ?borrow) * ?P + (?XL - ?YL))
        (Make.unsigned ?high * ?P + Make.unsigned ?low)"
    by (rule Int64.eqm_refl2[OF sym[OF target_raw]])
  have raw_related:
      "Int64.eqm
        ((?XH * ?P + ?XL) - (?YH * ?P + ?YL))
        (Make.unsigned ?high * ?P + Make.unsigned ?low)"
    by (rule Int64.eqm_trans[OF source_related],
        rule Int64.eqm_trans[OF combined target_related])
  have represented:
      "(Make.repr ((?XH * ?P + ?XL) - (?YH * ?P + ?YL)) :: compcert_int64) =
       Make.repr (Make.unsigned ?high * ?P + Make.unsigned ?low)"
    by (rule Int64.eqm_samerepr[OF raw_related])
  have left_form:
      "Make.sub (ofwords xh xl) (ofwords yh yl) =
       (Make.repr ((?XH * ?P + ?XL) - (?YH * ?P + ?YL)) :: compcert_int64)"
    unfolding Int64.sub_def using ofwords_add'[of xh xl] ofwords_add'[of yh yl]
    by simp
  have right_form:
      "ofwords ?high ?low =
       (Make.repr (Make.unsigned ?high * ?P + Make.unsigned ?low) :: compcert_int64)"
    by (rule ofwords_add)
  show ?thesis using left_form right_form represented by simp
qed

lemma decompose_sub':
  "Make.sub (ofwords xh xl) (ofwords yh yl) =
    ofwords
      (Make.add (Make.add xh (Make.not yh))
        (Make.add_carry 32 xl (Make.not yl) Make.one))
      (Make.sub xl yl)"
proof -
  let ?borrow = "Make.sub_borrow xl yl Make.zero"
  let ?carry = "Make.add_carry 32 xl (Make.not yl) Make.one"
  have zero_unsigned:
      "Make.unsigned (Make.zero::compcert_int32) = 0"
    by (rule Int.unsigned_zero)
  have borrow_cases: "?borrow = Make.zero \<or> ?borrow = Make.one"
    unfolding Int.sub_borrow_def using zero_unsigned by auto
  have borrow_carry:
      "?borrow = Make.xor ?carry Make.one"
    using Int.sub_borrow_add_carry[of Make.zero xl yl]
    by (simp add: Int.xor_zero_one)
  have xor_borrow: "Make.xor ?borrow Make.one = ?carry"
  proof -
    have "Make.xor ?borrow Make.one =
        Make.xor (Make.xor ?carry Make.one) Make.one"
      using borrow_carry by simp
    also have "... = Make.xor ?carry (Make.xor Make.one Make.one)"
      by (rule Int.xor_assoc)
    also have "... = ?carry" by (simp add: Int.xor_idem Int.xor_zero)
    finally show ?thesis .
  qed
  have high_rewrite:
      "Make.sub (Make.sub xh yh) ?borrow =
       Make.add (Make.add xh (Make.not yh)) ?carry"
    using Int.sub_add_not_3[OF borrow_cases, of xh yh] xor_borrow by simp
  show ?thesis using decompose_sub[of xh xl yh yl] high_rewrite by simp
qed

definition mul' :: "compcert_int32 \<Rightarrow> compcert_int32 \<Rightarrow> compcert_int64" where
  "mul' x y = Make.repr (Make.unsigned x * Make.unsigned y)"

lemma mul'_mulhu:
  "mul' x y = ofwords (Make.mulhu 32 x y) (Make.mul x y)"
proof -
  let ?P = "Int.modulus"
  let ?p = "Make.unsigned x * Make.unsigned y"
  let ?q = "?p div ?P"
  let ?r = "?p mod ?P"
  have x_range: "0 \<le> Make.unsigned x" "Make.unsigned x < ?P"
    using Int.unsigned_range[of x] by auto
  have y_range: "0 \<le> Make.unsigned y" "Make.unsigned y < ?P"
    using Int.unsigned_range[of y] by auto
  have modulus_positive: "0 < ?P" by (rule Int.modulus_pos)
  have product_range: "0 \<le> ?p" "?p < ?P * ?P"
  proof -
    show "0 \<le> ?p" using x_range y_range by simp
    show "?p < ?P * ?P"
    proof (cases "Make.unsigned y = 0")
      case True
      then show ?thesis using modulus_positive by simp
    next
      case False
      have y_positive: "0 < Make.unsigned y" using y_range False by simp
      have first:
          "Make.unsigned x * Make.unsigned y < ?P * Make.unsigned y"
        by (rule mult_strict_right_mono[OF x_range(2) y_positive])
      have second: "?P * Make.unsigned y < ?P * ?P"
        by (rule mult_strict_left_mono[OF y_range(2) modulus_positive])
      show ?thesis by (rule less_trans[OF first second])
    qed
  qed
  have recomposed: "?q * ?P + ?r = ?p"
    by (rule div_mult_mod_eq)
  have remainder_range: "0 \<le> ?r" "?r < ?P"
    using modulus_positive by simp_all
  have quotient_range: "0 \<le> ?q" "?q < ?P"
  proof -
    have quotient_nonnegative_iff: "0 \<le> ?q \<longleftrightarrow> 0 \<le> ?p"
      by (rule pos_imp_zdiv_nonneg_iff[OF modulus_positive])
    show "0 \<le> ?q" using quotient_nonnegative_iff product_range by simp
    show "?q < ?P"
    proof (rule ccontr)
      assume "\<not> ?q < ?P"
      then have modulus_le: "?P \<le> ?q" by simp
      have product_le: "?P * ?P \<le> ?q * ?P"
        by (rule mult_right_mono[OF modulus_le])
          (use modulus_positive in simp)
      have quotient_product_le: "?q * ?P \<le> ?p"
        using recomposed remainder_range by linarith
      show False using product_range(2) product_le quotient_product_le by linarith
    qed
  qed
  have quotient_upper: "?q \<le> Int.max_unsigned"
    using quotient_range by (simp add: Int.max_unsigned_def)
  have remainder_upper: "?r \<le> Int.max_unsigned"
    using remainder_range by (simp add: Int.max_unsigned_def)
  have high_value: "Make.unsigned (Make.mulhu 32 x y) = ?q"
    unfolding Int.mulhu_def
    by (rule Int.unsigned_repr[OF quotient_range(1) quotient_upper])
  have low_value: "Make.unsigned (Make.mul x y) = ?r"
    unfolding Int.mul_def
    using Int.unsigned_repr_eq[of ?p] by simp
  have power: "two_p 32 = ?P"
    by (simp add: Int.modulus_def two_p_def)
  have right_form:
      "ofwords (Make.mulhu 32 x y) (Make.mul x y) =
       (Make.repr (?q * ?P + ?r) :: compcert_int64)"
    using ofwords_add[of "Make.mulhu 32 x y" "Make.mul x y"]
      high_value low_value power by simp
  show ?thesis unfolding mul'_def using right_form recomposed by simp
qed

lemma decompose_mul:
  "Make.mul (ofwords xh xl) (ofwords yh yl) =
    ofwords
      (Make.add (Make.add (hiword (mul' xl yl)) (Make.mul xl yh))
        (Make.mul xh yl))
      (loword (mul' xl yl))"
proof -
  let ?P = "two_p 32"
  let ?XH = "Make.unsigned xh"
  let ?XL = "Make.unsigned xl"
  let ?YH = "Make.unsigned yh"
  let ?YL = "Make.unsigned yl"
  let ?ph = "hiword (mul' xl yl)"
  let ?pl = "loword (mul' xl yl)"
  let ?PH = "Make.unsigned ?ph"
  let ?PL = "Make.unsigned ?pl"
  let ?high = "Make.add (Make.add ?ph (Make.mul xl yh)) (Make.mul xh yl)"
  have product_recompose:
      "Make.unsigned (mul' xl yl) = ?PH * ?P + ?PL"
    using ofwords_recompose[of "mul' xl yl"] ofwords_add'[of ?ph ?pl]
    by simp
  have low_cross:
      "Int.eqm (Make.unsigned (Make.mul xl yh)) (?XL * ?YH)"
    unfolding Int.mul_def by (rule Int.eqm_unsigned_repr_l, rule Int.eqm_refl)
  have high_cross:
      "Int.eqm (Make.unsigned (Make.mul xh yl)) (?XH * ?YL)"
    unfolding Int.mul_def by (rule Int.eqm_unsigned_repr_l, rule Int.eqm_refl)
  have inner_high:
      "Int.eqm (Make.unsigned (Make.add ?ph (Make.mul xl yh)))
        (?PH + ?XL * ?YH)"
    by (rule Int.eqm_trans[OF Int.eqm_sym[OF int_add_unsigned_eqm]],
        rule Int.eqm_add[OF Int.eqm_refl low_cross])
  have complete_high:
      "Int.eqm (Make.unsigned ?high) ((?PH + ?XL * ?YH) + ?XH * ?YL)"
    by (rule Int.eqm_trans[OF Int.eqm_sym[OF int_add_unsigned_eqm]],
        rule Int.eqm_add[OF inner_high high_cross])
  have target_scaled:
      "Int64.eqm (Make.unsigned ?high * ?P)
        (((?PH + ?XL * ?YH) + ?XH * ?YL) * ?P)"
    by (rule eqm_mul_2p32[OF complete_high])
  have target_related:
      "Int64.eqm (Make.unsigned ?high * ?P + ?PL)
        (((?PH + ?XL * ?YH) + ?XH * ?YL) * ?P + ?PL)"
    by (rule Int64.eqm_add[OF target_scaled Int64.eqm_refl])
  have product_low_related:
      "Int64.eqm (Make.unsigned (mul' xl yl)) (?XL * ?YL)"
    unfolding mul'_def
    by (rule Int64.eqm_unsigned_repr_l, rule Int64.eqm_refl)
  have modulus_square: "?P * ?P = Int64.modulus"
    by (simp add: Int64.modulus_def two_p_def)
  have discard_high_product:
      "Int64.eqm
        ((?XH * ?P + ?XL) * (?YH * ?P + ?YL))
        (?XL * ?YL + (?XL * ?YH + ?XH * ?YL) * ?P)"
    unfolding Int64.eqm_def Zbits.eqmod_def
  proof (intro exI[of _ "?XH * ?YH"])
    show "(?XH * ?P + ?XL) * (?YH * ?P + ?YL) =
      ?XL * ?YL + (?XL * ?YH + ?XH * ?YL) * ?P +
        (?XH * ?YH) * Int64.modulus"
      using modulus_square by (simp add: algebra_simps)
  qed
  have middle_related:
      "Int64.eqm
        (((?PH + ?XL * ?YH) + ?XH * ?YL) * ?P + ?PL)
        (?XL * ?YL + (?XL * ?YH + ?XH * ?YL) * ?P)"
  proof -
    have rearranged:
        "((?PH + ?XL * ?YH) + ?XH * ?YL) * ?P + ?PL =
          (?PH * ?P + ?PL) + (?XL * ?YH + ?XH * ?YL) * ?P"
      by (simp add: algebra_simps)
    have product_form:
        "?PH * ?P + ?PL = Make.unsigned (mul' xl yl)"
      using product_recompose by simp
    show ?thesis
      using product_low_related
      unfolding rearranged product_form
      by (rule Int64.eqm_add[OF _ Int64.eqm_refl])
  qed
  have raw_related:
      "Int64.eqm
        ((?XH * ?P + ?XL) * (?YH * ?P + ?YL))
        (Make.unsigned ?high * ?P + ?PL)"
    by (rule Int64.eqm_trans[OF discard_high_product],
        rule Int64.eqm_trans[OF Int64.eqm_sym[OF middle_related]
          Int64.eqm_sym[OF target_related]])
  have represented:
      "(Make.repr ((?XH * ?P + ?XL) * (?YH * ?P + ?YL)) :: compcert_int64) =
       Make.repr (Make.unsigned ?high * ?P + ?PL)"
    by (rule Int64.eqm_samerepr[OF raw_related])
  have left_form:
      "Make.mul (ofwords xh xl) (ofwords yh yl) =
       (Make.repr ((?XH * ?P + ?XL) * (?YH * ?P + ?YL)) :: compcert_int64)"
    unfolding Int64.mul_def using ofwords_add'[of xh xl] ofwords_add'[of yh yl]
    by simp
  have right_form:
      "ofwords ?high ?pl =
       (Make.repr (Make.unsigned ?high * ?P + ?PL) :: compcert_int64)"
    by (rule ofwords_add)
  show ?thesis using left_form right_form represented by simp
qed

lemma decompose_mul_2:
  "Make.mul (ofwords xh xl) (ofwords yh yl) =
    ofwords
      (Make.add (Make.add (Make.mulhu 32 xl yl) (Make.mul xl yh))
        (Make.mul xh yl))
      (Make.mul xl yl)"
  using decompose_mul[of xh xl yh yl] mul'_mulhu[of xl yl]
    hi_ofwords[of "Make.mulhu 32 xl yl" "Make.mul xl yl"]
    lo_ofwords[of "Make.mulhu 32 xl yl" "Make.mul xl yl"]
  by simp

lemma decompose_ltu:
  "Make.ltu (ofwords xh xl) (ofwords yh yl) =
    (if Make.eq xh yh then Make.ltu xl yl else Make.ltu xh yh)"
proof -
  have xl_range: "0 \<le> Make.unsigned xl" "Make.unsigned xl < Int.modulus"
    using Int.unsigned_range[of xl] by auto
  have yl_range: "0 \<le> Make.unsigned yl" "Make.unsigned yl < Int.modulus"
    using Int.unsigned_range[of yl] by auto
  have x_value:
      "Make.unsigned (ofwords xh xl) =
       Make.unsigned xh * two_p 32 + Make.unsigned xl"
    by (rule ofwords_add')
  have y_value:
      "Make.unsigned (ofwords yh yl) =
       Make.unsigned yh * two_p 32 + Make.unsigned yl"
    by (rule ofwords_add')
  show ?thesis
    using x_value y_value xl_range yl_range
    by (cases "Make.unsigned xh = Make.unsigned yh";
        cases "Make.unsigned xh < Make.unsigned yh";
        simp add: Int64.ltu_def Int.ltu_def Int.eq_def
          Int.modulus_def two_p_def; linarith)
qed

lemma decompose_leu:
  "(\<not> Make.ltu (ofwords yh yl) (ofwords xh xl)) =
    (if Make.eq xh yh then (\<not> Make.ltu yl xl) else Make.ltu xh yh)"
proof (cases "Make.eq xh yh")
  case True
  then have equal_high: "xh = yh" using Int.eq_iff by simp
  show ?thesis using True equal_high decompose_ltu[of yh yl xh xl] by simp
next
  case False
  have formula:
      "(\<not> Make.ltu yh xh) \<longleftrightarrow>
       (Make.ltu xh yh \<or> Make.eq xh yh)"
    by (rule Int.not_ltu)
  have not_reverse:
      "(\<not> Make.ltu yh xh) = Make.ltu xh yh"
    using formula False by simp
  show ?thesis using False decompose_ltu[of yh yl xh xl] not_reverse
    Int.eq_sym[of xh yh] by simp
qed

lemma decompose_lt:
  "Make.lt 64 (ofwords xh xl) (ofwords yh yl) =
    (if Make.eq xh yh then Make.ltu xl yl else Make.lt 32 xh yh)"
proof -
  have xl_range: "0 \<le> Make.unsigned xl" "Make.unsigned xl < Int.modulus"
    using Int.unsigned_range[of xl] by auto
  have yl_range: "0 \<le> Make.unsigned yl" "Make.unsigned yl < Int.modulus"
    using Int.unsigned_range[of yl] by auto
  have x_value:
      "Make.signed 64 (ofwords xh xl) =
       Make.signed 32 xh * two_p 32 + Make.unsigned xl"
    by (rule ofwords_add'')
  have y_value:
      "Make.signed 64 (ofwords yh yl) =
       Make.signed 32 yh * two_p 32 + Make.unsigned yl"
    by (rule ofwords_add'')
  show ?thesis
    using x_value y_value xl_range yl_range Int.eq_signed[of xh yh]
    by (cases "Make.signed 32 xh = Make.signed 32 yh";
        cases "Make.signed 32 xh < Make.signed 32 yh";
        simp add: Int64.lt_def Int.lt_def Int.ltu_def
          Int.modulus_def two_p_def; linarith)
qed

lemma decompose_le:
  "(\<not> Make.lt 64 (ofwords yh yl) (ofwords xh xl)) =
    (if Make.eq xh yh then (\<not> Make.ltu yl xl) else Make.lt 32 xh yh)"
proof (cases "Make.eq xh yh")
  case True
  then have equal_high: "xh = yh" using Int.eq_iff by simp
  show ?thesis using True equal_high decompose_lt[of yh yl xh xl] by simp
next
  case False
  have formula:
      "(\<not> Make.lt 32 yh xh) \<longleftrightarrow>
       (Make.lt 32 xh yh \<or> Make.eq xh yh)"
    by (rule Int.not_lt)
  have not_reverse:
      "(\<not> Make.lt 32 yh xh) = Make.lt 32 xh yh"
    using formula False by simp
  show ?thesis using False decompose_lt[of yh yl xh xl] not_reverse
    Int.eq_sym[of xh yh] by simp
qed

lemma int_unsigned_range:
  "0 \<le> Int.unsigned x \<and> Int.unsigned x \<le> Int64.max_unsigned"
proof -
  note range = Int.unsigned_range[of x]
  show ?thesis using range
    by (simp add: Int.modulus_def Int64.max_unsigned_def Int64.modulus_def; linarith)
qed

lemma int_unsigned_repr:
  "Int64.unsigned (Int64.repr (Int.unsigned x)) = Int.unsigned x"
proof -
  have lower: "0 \<le> Int.unsigned x" and upper:
      "Int.unsigned x \<le> Int64.max_unsigned"
    using int_unsigned_range[of x] by auto
  show ?thesis by (rule Int64.unsigned_repr[OF lower upper])
qed

lemma int_sub_ltu:
  assumes "Int.ltu x y"
  shows "Make.unsigned (Make.sub y x) =
    Make.unsigned
      (Make.sub (Make.repr (Make.unsigned y) :: compcert_int64)
        (Make.repr (Make.unsigned x) :: compcert_int64))"
proof -
  have difference_range:
      "0 \<le> Make.unsigned y - Make.unsigned x \<and>
       Make.unsigned y - Make.unsigned x \<le> Make.unsigned y"
    by (rule Int.sub_ltu[OF assms])
  have source_upper: "Make.unsigned y - Make.unsigned x \<le> Int.max_unsigned"
    using difference_range Int.unsigned_range_2[of y] by linarith
  have target_upper: "Make.unsigned y - Make.unsigned x \<le> Int64.max_unsigned"
    using source_upper
    by (simp add: Int.max_unsigned_def Int.modulus_def
        Int64.max_unsigned_def Int64.modulus_def; linarith)
  have source:
      "Make.unsigned (Make.sub y x) = Make.unsigned y - Make.unsigned x"
    unfolding Int.sub_def
    by (rule Int.unsigned_repr) (use difference_range source_upper in simp)+
  have y_wide:
      "Make.unsigned (Make.repr (Make.unsigned y) :: compcert_int64) =
       Make.unsigned y"
    using wide_shift_unsigned[of y] by (simp add: wide_shift_def)
  have x_wide:
      "Make.unsigned (Make.repr (Make.unsigned x) :: compcert_int64) =
       Make.unsigned x"
    using wide_shift_unsigned[of x] by (simp add: wide_shift_def)
  have target_raw:
      "Make.unsigned
        (Make.repr (Make.unsigned y - Make.unsigned x) :: compcert_int64) =
       Make.unsigned y - Make.unsigned x"
    by (rule Int64.unsigned_repr)
      (use difference_range target_upper in simp)+
  have target:
      "Make.unsigned
        (Make.sub (Make.repr (Make.unsigned y) :: compcert_int64)
          (Make.repr (Make.unsigned x) :: compcert_int64)) =
       Make.unsigned y - Make.unsigned x"
    unfolding Int64.sub_def using y_wide x_wide target_raw by simp
  show ?thesis using source target by simp
qed

end

declare Int64.int_of_one_bits'.simps[simp]

definition byte_modulus :: int where "byte_modulus = 256"
definition int_modulus :: int where "int_modulus = 4294967296"
definition int64_modulus :: int where "int64_modulus = 18446744073709551616"

definition byte_eqm :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "byte_eqm x y \<longleftrightarrow> x mod byte_modulus = y mod byte_modulus"

definition int_eqm :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "int_eqm x y \<longleftrightarrow> x mod int_modulus = y mod int_modulus"

definition int64_eqm :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "int64_eqm x y \<longleftrightarrow> x mod int64_modulus = y mod int64_modulus"

definition int_max_unsigned :: int where "int_max_unsigned = 4294967295"
definition int_max_signed :: int where "int_max_signed = 2147483647"
definition int_min_signed :: int where "int_min_signed = -2147483648"
definition int64_max_unsigned :: int where "int64_max_unsigned = 18446744073709551615"
definition int64_max_signed :: int where "int64_max_signed = 9223372036854775807"
definition int64_min_signed :: int where "int64_min_signed = -9223372036854775808"

lemma byte_eqm_refl [simp]: "byte_eqm x x"
  by (simp add: byte_eqm_def)

lemma byte_eqm_sym: "byte_eqm x y \<Longrightarrow> byte_eqm y x"
  by (simp add: byte_eqm_def)

lemma byte_eqm_trans: "byte_eqm x y \<Longrightarrow> byte_eqm y z \<Longrightarrow> byte_eqm x z"
  by (simp add: byte_eqm_def)

lemma byte_eqm_add_256 [simp]: "byte_eqm (x + 256 * k) x"
  by (simp add: byte_eqm_def byte_modulus_def mod_add_left_eq)

end
