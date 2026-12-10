(* Generated from Rocq statements, not target statements. *)
theory IntLib_Source_Statements_Test imports "SimpleC_SL.IntLib" begin
unbundle bit_operations_syntax
abbreviation source_land :: "int \<Rightarrow> int \<Rightarrow> int" where "source_land x y \<equiv> x AND y"
abbreviation source_lor :: "int \<Rightarrow> int \<Rightarrow> int" where "source_lor x y \<equiv> x OR y"
abbreviation source_ldiff :: "int \<Rightarrow> int \<Rightarrow> int" where "source_ldiff x y \<equiv> x AND NOT y"
abbreviation source_lxor :: "int \<Rightarrow> int \<Rightarrow> int" where "source_lxor x y \<equiv> x XOR y"

lemma source_statement_Zland_land:
  fixes x y c :: int
  shows "source_land (source_land x y) c = source_land (source_land x c) (source_land y c)"
  by (rule IntLib.Zland_land[where ?x.0="x" and ?y.0="y" and ?c.0="c"]; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Byte_cast_correct:
  fixes x :: int
  shows "Byte.eqm x (unsigned_last_nbits x 8)"
  by (rule IntLib.Byte_cast_correct[where ?x.0="x"]; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_UByte_cast_correct:
  fixes x :: int
  shows "Byte.eqm x (signed_last_nbits x 8)"
  by (rule IntLib.UByte_cast_correct[where ?x.0="x"]; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Int_cast_correct:
  fixes x :: int
  assumes source_1: "(Int.min_signed \<le> x) \<and> (x \<le> Int.max_signed)"
  shows "Int.cast_unsigned x = unsigned_last_nbits x 32"
  by (rule IntLib.Int_cast_correct[where ?x.0="x"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_UInt_cast_correct:
  fixes x :: int
  assumes source_1: "(0 \<le> x) \<and> (x \<le> Int.max_unsigned)"
  shows "Int.cast_signed x = signed_last_nbits x 32"
  by (rule IntLib.UInt_cast_correct[where ?x.0="x"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Int64_cast_correct:
  fixes x :: int
  assumes source_1: "(Int64.min_signed \<le> x) \<and> (x \<le> Int64.max_signed)"
  shows "Int64.cast_unsigned x = unsigned_last_nbits x 64"
  by (rule IntLib.Int64_cast_correct[where ?x.0="x"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_UInt64_cast_correct:
  fixes x :: int
  assumes source_1: "(0 \<le> x) \<and> (x \<le> Int64.max_unsigned)"
  shows "Int64.cast_signed x = signed_last_nbits x 64"
  by (rule IntLib.UInt64_cast_correct[where ?x.0="x"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_Lastnbits_mod_correct:
  fixes x n :: int
  assumes source_1: "n > 0"
  shows "x mod (pow2 n) = (unsigned_last_nbits x n) mod (pow2 n)"
  by (rule IntLib.unsigned_Lastnbits_mod_correct[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_Lastnbits_mod_correct:
  fixes x n :: int
  assumes source_1: "n > 0"
  shows "x mod (pow2 n) = (signed_last_nbits x n) mod (pow2 n)"
  by (rule IntLib.signed_Lastnbits_mod_correct[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_Lastnbits_range:
  fixes x n :: int
  assumes source_1: "n > 0"
  shows "(0 \<le> unsigned_last_nbits x n) \<and> (unsigned_last_nbits x n < (pow2 n))"
  by (rule IntLib.unsigned_Lastnbits_range[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_Lastnbits_range:
  fixes x n :: int
  assumes source_1: "n > 0"
  shows "(- (pow2 (n - 1)) \<le> signed_last_nbits x n) \<and> (signed_last_nbits x n < (pow2 (n - 1)))"
  by (rule IntLib.signed_Lastnbits_range[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_eq:
  fixes x n :: int
  assumes source_1: "(0 \<le> x) \<and> (x < (pow2 n))"
  shows "unsigned_last_nbits x n = x"
  by (rule IntLib.unsigned_last_nbits_eq[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_last_nbits_eq:
  fixes x n :: int
  assumes source_1: "n > 0"
    and source_2: "(- (pow2 (n - 1)) \<le> x) \<and> (x < (pow2 (n - 1)))"
  shows "signed_last_nbits x n = x"
  by (rule IntLib.signed_last_nbits_eq[where ?x.0="x" and ?n.0="n"]; insert source_1 source_2; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Int_signed_eq:
  fixes x :: int
  assumes source_1: "(Int.min_signed \<le> x) \<and> (x \<le> Int.max_signed)"
  shows "x = signed_last_nbits x 32"
  by (rule IntLib.Int_signed_eq[where ?x.0="x"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_UInt_unsigned_eq:
  fixes x :: int
  assumes source_1: "(0 \<le> x) \<and> (x \<le> Int.max_unsigned)"
  shows "x = unsigned_last_nbits x 32"
  by (rule IntLib.UInt_unsigned_eq[where ?x.0="x"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Int64_signed_eq:
  fixes x :: int
  assumes source_1: "(Int64.min_signed \<le> x) \<and> (x \<le> Int64.max_signed)"
  shows "x = signed_last_nbits x 64"
  by (rule IntLib.Int64_signed_eq[where ?x.0="x"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_UInt64_unsigned_eq:
  fixes x :: int
  assumes source_1: "(0 \<le> x) \<and> (x \<le> Int64.max_unsigned)"
  shows "x = unsigned_last_nbits x 64"
  by (rule IntLib.UInt64_unsigned_eq[where ?x.0="x"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_add_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n + y) n = unsigned_last_nbits (x + y) n"
  by (rule IntLib.unsigned_unsigned_add_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_add_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x + unsigned_last_nbits y n) n = unsigned_last_nbits (x + y) n"
  by (rule IntLib.unsigned_unsigned_add_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_sub_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n - y) n = unsigned_last_nbits (x - y) n"
  by (rule IntLib.unsigned_unsigned_sub_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_sub_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x - unsigned_last_nbits y n) n = unsigned_last_nbits (x - y) n"
  by (rule IntLib.unsigned_unsigned_sub_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_mul_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n * y) n = unsigned_last_nbits (x * y) n"
  by (rule IntLib.unsigned_unsigned_mul_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_mul_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x * unsigned_last_nbits y n) n = unsigned_last_nbits (x * y) n"
  by (rule IntLib.unsigned_unsigned_mul_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_mul_l_add_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n * y + z) n = unsigned_last_nbits (x * y + z) n"
  by (rule IntLib.unsigned_unsigned_mul_l_add_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_mul_r_add_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x * unsigned_last_nbits y n + z) n = unsigned_last_nbits (x * y + z) n"
  by (rule IntLib.unsigned_unsigned_mul_r_add_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_add_mul_l_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x + unsigned_last_nbits y n * z) n = unsigned_last_nbits (x + y * z) n"
  by (rule IntLib.unsigned_unsigned_add_mul_l_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_add_mul_r_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x + y * unsigned_last_nbits z n) n = unsigned_last_nbits (x + y * z) n"
  by (rule IntLib.unsigned_unsigned_add_mul_r_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_sub_mul_l_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x - unsigned_last_nbits y n * z) n = unsigned_last_nbits (x - y * z) n"
  by (rule IntLib.unsigned_unsigned_sub_mul_l_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_sub_mul_r_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x - y * unsigned_last_nbits z n) n = unsigned_last_nbits (x - y * z) n"
  by (rule IntLib.unsigned_unsigned_sub_mul_r_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_mul_l_sub_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n * y - z) n = unsigned_last_nbits (x * y - z) n"
  by (rule IntLib.unsigned_unsigned_mul_l_sub_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_mul_r_sub_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x * unsigned_last_nbits y n - z) n = unsigned_last_nbits (x * y - z) n"
  by (rule IntLib.unsigned_unsigned_mul_r_sub_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_mul_l_mul_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n * y * z) n = unsigned_last_nbits (x * y * z) n"
  by (rule IntLib.unsigned_unsigned_mul_l_mul_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_mul_r_mul_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x * unsigned_last_nbits y n * z) n = unsigned_last_nbits (x * (y * z)) n"
  by (rule IntLib.unsigned_unsigned_mul_r_mul_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_add_l_sub_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n + y - z) n = unsigned_last_nbits (x + y - z) n"
  by (rule IntLib.unsigned_unsigned_add_l_sub_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_add_r_sub_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x + unsigned_last_nbits y n - z) n = unsigned_last_nbits (x + (y - z)) n"
  by (rule IntLib.unsigned_unsigned_add_r_sub_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_add_l_add_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n + y + z) n = unsigned_last_nbits (x + y + z) n"
  by (rule IntLib.unsigned_unsigned_add_l_add_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_unsigned_add_r_add_other:
  fixes x y z n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x + unsigned_last_nbits y n + z) n = unsigned_last_nbits (x + (y + z)) n"
  by (rule IntLib.unsigned_unsigned_add_r_add_other[where ?x.0="x" and ?y.0="y" and ?z.0="z" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_revolutive:
  fixes x n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (unsigned_last_nbits x n) n = unsigned_last_nbits x n"
  by (rule IntLib.unsigned_revolutive[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Pow2Mod_less:
  fixes x n m :: int
  assumes source_1: "n \<ge> 0"
    and source_2: "m \<ge> 0"
    and source_3: "n \<le> m"
  shows "x mod (pow2 n) = (x mod (pow2 m)) mod (pow2 n)"
  by (rule IntLib.Pow2Mod_less[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Pow2Mod_greater:
  fixes x n m :: int
  assumes source_1: "n \<ge> 0"
    and source_2: "m \<ge> 0"
    and source_3: "n \<ge> m"
  shows "x mod (pow2 m) = (x mod (pow2 m)) mod (pow2 n)"
  by (rule IntLib.Pow2Mod_greater[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_revolutive_less:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n \<le> m"
  shows "unsigned_last_nbits (unsigned_last_nbits x m) n = unsigned_last_nbits x n"
  by (rule IntLib.unsigned_revolutive_less[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_revolutive_greater:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n \<ge> m"
  shows "unsigned_last_nbits (unsigned_last_nbits x m) n = unsigned_last_nbits x m"
  by (rule IntLib.unsigned_revolutive_greater[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_revolutive:
  fixes x n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (signed_last_nbits x n) n = signed_last_nbits x n"
  by (rule IntLib.signed_revolutive[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Pow2Mod_zero:
  fixes n m :: int
  assumes source_1: "n \<ge> 0"
    and source_2: "m \<ge> 0"
    and source_3: "n \<le> m"
  shows "((pow2 m)) mod ((pow2 n)) = 0"
  by (rule IntLib.Pow2Mod_zero[where ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Pow2Mod_self:
  fixes n m :: int
  assumes source_1: "n \<ge> 0"
    and source_2: "m \<ge> 0"
    and source_3: "n > m"
  shows "((pow2 m)) mod ((pow2 n)) = (pow2 m)"
  by (rule IntLib.Pow2Mod_self[where ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_revolutive_less:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n \<le> m"
  shows "signed_last_nbits (signed_last_nbits x m) n = signed_last_nbits x n"
  by (rule IntLib.signed_revolutive_less[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_revolutive_greater:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n > m"
  shows "signed_last_nbits (signed_last_nbits x m) n = signed_last_nbits x m"
  by (rule IntLib.signed_revolutive_greater[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_revolutive:
  fixes x n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (unsigned_last_nbits x n) n = signed_last_nbits x n"
  by (rule IntLib.signed_unsigned_revolutive[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_revolutive_less:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n \<le> m"
  shows "signed_last_nbits (unsigned_last_nbits x m) n = signed_last_nbits x n"
  by (rule IntLib.signed_unsigned_revolutive_less[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_revolutive_greater:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n > m"
  shows "signed_last_nbits (unsigned_last_nbits x m) n = unsigned_last_nbits x m"
  by (rule IntLib.signed_unsigned_revolutive_greater[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_revolutive:
  fixes x n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (signed_last_nbits x n) n = unsigned_last_nbits x n"
  by (rule IntLib.unsigned_signed_revolutive[where ?x.0="x" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_revolutive_less:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n \<le> m"
  shows "unsigned_last_nbits (signed_last_nbits x m) n = unsigned_last_nbits x n"
  by (rule IntLib.unsigned_signed_revolutive_less[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_revolutive_greater_pos:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n > m"
    and source_4: "signed_last_nbits x m \<ge> 0"
  shows "unsigned_last_nbits (signed_last_nbits x m) n = unsigned_last_nbits x m"
  by (rule IntLib.unsigned_signed_revolutive_greater_pos[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3 source_4; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_revolutive_greater_neg:
  fixes x n m :: int
  assumes source_1: "n > 0"
    and source_2: "m > 0"
    and source_3: "n > m"
    and source_4: "signed_last_nbits x m < 0"
  shows "unsigned_last_nbits (signed_last_nbits x m) n = (pow2 n) - (pow2 m) + unsigned_last_nbits x m"
  by (rule IntLib.unsigned_signed_revolutive_greater_neg[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2 source_3 source_4; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_sub_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (unsigned_last_nbits x n - y) n = signed_last_nbits (x - y) n"
  by (rule IntLib.signed_unsigned_sub_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_sub_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (x - unsigned_last_nbits y n) n = signed_last_nbits (x - y) n"
  by (rule IntLib.signed_unsigned_sub_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_add_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (unsigned_last_nbits x n + y) n = signed_last_nbits (x + y) n"
  by (rule IntLib.signed_unsigned_add_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_add_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (x + unsigned_last_nbits y n) n = signed_last_nbits (x + y) n"
  by (rule IntLib.signed_unsigned_add_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_mul_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (unsigned_last_nbits x n * y) n = signed_last_nbits (x * y) n"
  by (rule IntLib.signed_unsigned_mul_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_unsigned_mul_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (x * unsigned_last_nbits y n) n = signed_last_nbits (x * y) n"
  by (rule IntLib.signed_unsigned_mul_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_signed_add_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (x + signed_last_nbits y n) n = signed_last_nbits (x + y) n"
  by (rule IntLib.signed_signed_add_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_signed_add_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (signed_last_nbits x n + y) n = signed_last_nbits (x + y) n"
  by (rule IntLib.signed_signed_add_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_signed_sub_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (x - signed_last_nbits y n) n = signed_last_nbits (x - y) n"
  by (rule IntLib.signed_signed_sub_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_signed_sub_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (signed_last_nbits x n - y) n = signed_last_nbits (x - y) n"
  by (rule IntLib.signed_signed_sub_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_signed_mul_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (signed_last_nbits x n * y) n = signed_last_nbits (x * y) n"
  by (rule IntLib.signed_signed_mul_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_signed_signed_mul_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "signed_last_nbits (x * signed_last_nbits y n) n = signed_last_nbits (x * y) n"
  by (rule IntLib.signed_signed_mul_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_add_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (signed_last_nbits x n + y) n = unsigned_last_nbits (x + y) n"
  by (rule IntLib.unsigned_signed_add_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_add_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x + signed_last_nbits y n) n = unsigned_last_nbits (x + y) n"
  by (rule IntLib.unsigned_signed_add_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_sub_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (signed_last_nbits x n - y) n = unsigned_last_nbits (x - y) n"
  by (rule IntLib.unsigned_signed_sub_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_sub_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x - signed_last_nbits y n) n = unsigned_last_nbits (x - y) n"
  by (rule IntLib.unsigned_signed_sub_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_mul_l:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (signed_last_nbits x n * y) n = unsigned_last_nbits (x * y) n"
  by (rule IntLib.unsigned_signed_mul_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_signed_mul_r:
  fixes x y n :: int
  assumes source_1: "n > 0"
  shows "unsigned_last_nbits (x * signed_last_nbits y n) n = unsigned_last_nbits (x * y) n"
  by (rule IntLib.unsigned_signed_mul_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Ztestbits_unsigned_eq:
  fixes x n m :: int
  assumes source_1: "m < n"
  shows "Ztestbit (unsigned_last_nbits x n) m = Ztestbit x m"
  by (rule IntLib.Ztestbits_unsigned_eq[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Ztestbits_unsigned_high:
  fixes x n m :: int
  assumes source_1: "(0 \<le> n) \<and> (n \<le> m)"
  shows "Ztestbit (unsigned_last_nbits x n) m = False"
  by (rule IntLib.Ztestbits_unsigned_high[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Ztestbits_signed_eq:
  fixes x n m :: int
  assumes source_1: "(0 \<le> m) \<and> (m < n)"
  shows "Ztestbit (signed_last_nbits x n) m = Ztestbit x m"
  by (rule IntLib.Ztestbits_signed_eq[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Ztestbits_signed_high_lt:
  fixes x n m :: int
  assumes source_1: "(0 \<le> n) \<and> (n \<le> m)"
    and source_2: "x mod (pow2 n) < (pow2 (n - 1))"
  shows "Ztestbit (signed_last_nbits x n) m = False"
  by (rule IntLib.Ztestbits_signed_high_lt[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Ztestbits_signed_high_ge:
  fixes x n m :: int
  assumes source_1: "(0 \<le> n) \<and> (n \<le> m)"
    and source_2: "x mod (pow2 n) \<ge> (pow2 (n - 1))"
  shows "Ztestbit (signed_last_nbits x n) m = True"
  by (rule IntLib.Ztestbits_signed_high_ge[where ?x.0="x" and ?n.0="n" and ?m.0="m"]; insert source_1 source_2; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_Ztestbits_signed_high:
  fixes x n m :: int
  assumes source_1: "(0 \<le> n) \<and> (n \<le> m)"
  shows "Ztestbit (signed_last_nbits x n) m = (x mod (pow2 n) \<ge> (pow2 (n - 1)))"
  by (rule IntLib.Ztestbits_signed_high[where ?x.0="x" and ?n.0="n" and ?m.0="m", unfolded unsigned_last_nbits_def]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_land_distr:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
  shows "unsigned_last_nbits (source_land x y) n = source_land (unsigned_last_nbits x n) (unsigned_last_nbits y n)"
  by (rule IntLib.unsigned_last_nbits_land_distr[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_lor_distr:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
  shows "unsigned_last_nbits (source_lor x y) n = source_lor (unsigned_last_nbits x n) (unsigned_last_nbits y n)"
  by (rule IntLib.unsigned_last_nbits_lor_distr[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_ldiff_distr:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
  shows "unsigned_last_nbits (source_ldiff x y) n = source_ldiff (unsigned_last_nbits x n) (unsigned_last_nbits y n)"
  by (rule IntLib.unsigned_last_nbits_ldiff_distr[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_lxor_distr:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
  shows "unsigned_last_nbits (source_lxor x y) n = source_lxor (unsigned_last_nbits x n) (unsigned_last_nbits y n)"
  by (rule IntLib.unsigned_last_nbits_lxor_distr[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_land_missing_l:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
    and source_2: "(0 \<le> x) \<and> (x < (pow2 n))"
  shows "unsigned_last_nbits (source_land x y) n = source_land x y"
  by (rule IntLib.unsigned_last_nbits_land_missing_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1 source_2; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_land_missing_r:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
    and source_2: "(0 \<le> y) \<and> (y < (pow2 n))"
  shows "unsigned_last_nbits (source_land x y) n = source_land x y"
  by (rule IntLib.unsigned_last_nbits_land_missing_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1 source_2; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_land_clear_l:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
  shows "source_land (unsigned_last_nbits x n) (unsigned_last_nbits y n) = source_land x (unsigned_last_nbits y n)"
  by (rule IntLib.unsigned_last_nbits_land_clear_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_land_clear_r:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
  shows "source_land (unsigned_last_nbits x n) (unsigned_last_nbits y n) = source_land (unsigned_last_nbits x n) y"
  by (rule IntLib.unsigned_last_nbits_land_clear_r[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_lor_distr_missing:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
    and source_2: "(0 \<le> x) \<and> (x < (pow2 n))"
    and source_3: "(0 \<le> y) \<and> (y < (pow2 n))"
  shows "unsigned_last_nbits (source_lor x y) n = source_lor x y"
  by (rule IntLib.unsigned_last_nbits_lor_distr_missing[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_ldiff_distr_missing_l:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
    and source_2: "(0 \<le> x) \<and> (x < (pow2 n))"
  shows "unsigned_last_nbits (source_ldiff x y) n = source_ldiff x y"
  by (rule IntLib.unsigned_last_nbits_ldiff_distr_missing_l[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1 source_2; (simp only: unsigned_last_nbits_def)?; blast)

lemma source_statement_unsigned_last_nbits_lxor_distr_missing:
  fixes x y n :: int
  assumes source_1: "0 \<le> n"
    and source_2: "(0 \<le> x) \<and> (x < (pow2 n))"
    and source_3: "(0 \<le> y) \<and> (y < (pow2 n))"
  shows "unsigned_last_nbits (source_lxor x y) n = source_lxor x y"
  by (rule IntLib.unsigned_last_nbits_lxor_distr_missing[where ?x.0="x" and ?y.0="y" and ?n.0="n"]; insert source_1 source_2 source_3; (simp only: unsigned_last_nbits_def)?; blast)

end
