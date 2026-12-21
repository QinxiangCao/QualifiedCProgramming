theory Printer_Variadic
  imports IsabellePrinterPrelude
begin

text \<open>The pack is a logical input. Its binary encoding, including numeric
  tags and the order of the prefix bits, follows SeparationLogic/Variadic.v.\<close>

datatype (plugins del: "quickcheck") va_arg =
    IntArg int | UIntArg int | LongArg int | ULongArg int | LongLongArg int | ULongLongArg int | Int128Arg int | UInt128Arg int | PtrIntArg int | PtrUIntArg int | PtrCharArg int | PtrSCharArg int | PtrVoidArg int | VaPtrArg string int | DoubleArg fp64 | LongDoubleArg fp128

definition va_at :: "va_arg list \<Rightarrow> int \<Rightarrow> va_arg \<Rightarrow> bool" where
  "va_at args k v \<longleftrightarrow> 0 \<le> k \<and> nat k < length args \<and> args ! nat k = v"

lemma va_at_head: "va_at (x # xs) 0 y \<longleftrightarrow> x = y"
  by (simp add: va_at_def)

lemma va_at_tail: "0 < k \<Longrightarrow> va_at (x # xs) k y \<longleftrightarrow> va_at xs (k - 1) y"
  by (subgoal_tac "nat k = Suc (nat (k - 1))"; auto simp: va_at_def)

lemma va_at_nil: "\<not> va_at [] k y"
  by (simp add: va_at_def)

fun va_pair :: "num \<Rightarrow> num \<Rightarrow> num" where
  "va_pair Num.One q = Num.Bit0 q"
| "va_pair (Num.Bit0 p) q = Num.Bit1 (Num.Bit0 (va_pair p q))"
| "va_pair (Num.Bit1 p) q = Num.Bit1 (Num.Bit1 (va_pair p q))"

definition va_Z :: "int \<Rightarrow> num" where
  "va_Z z = (if z = 0 then Num.One else if z > 0 then Num.Bit0 (num_of_nat (nat z))
             else Num.Bit1 (num_of_nat (nat (-z))))"

fun va_type_code :: "string \<Rightarrow> num" where
  "va_type_code [] = Num.One"
| "va_type_code (ch # rest) =
     Num.Bit0 (va_pair (va_Z (of_char ch)) (va_type_code rest))"

fun va_encode_arg :: "va_arg \<Rightarrow> num" where
  "va_encode_arg (IntArg z) = va_pair (num_of_nat 1) (va_Z z)"
| "va_encode_arg (UIntArg z) = va_pair (num_of_nat 2) (va_Z z)"
| "va_encode_arg (LongArg z) = va_pair (num_of_nat 3) (va_Z z)"
| "va_encode_arg (ULongArg z) = va_pair (num_of_nat 4) (va_Z z)"
| "va_encode_arg (LongLongArg z) = va_pair (num_of_nat 5) (va_Z z)"
| "va_encode_arg (ULongLongArg z) = va_pair (num_of_nat 6) (va_Z z)"
| "va_encode_arg (Int128Arg z) = va_pair (num_of_nat 7) (va_Z z)"
| "va_encode_arg (UInt128Arg z) = va_pair (num_of_nat 8) (va_Z z)"
| "va_encode_arg (PtrIntArg z) = va_pair (num_of_nat 9) (va_Z z)"
| "va_encode_arg (PtrUIntArg z) = va_pair (num_of_nat 10) (va_Z z)"
| "va_encode_arg (PtrCharArg z) = va_pair (num_of_nat 11) (va_Z z)"
| "va_encode_arg (PtrSCharArg z) = va_pair (num_of_nat 15) (va_Z z)"
| "va_encode_arg (PtrVoidArg z) = va_pair (num_of_nat 12) (va_Z z)"
| "va_encode_arg (VaPtrArg key z) = va_pair (num_of_nat 16) (va_pair (va_type_code key) (va_Z z))"
| "va_encode_arg (DoubleArg z) = va_pair (num_of_nat 13) (va_Z (bits_of_fp64 z))"
| "va_encode_arg (LongDoubleArg z) = va_pair (num_of_nat 14) (va_Z (bits_of_fp128 z))"

fun va_encode_args :: "va_arg list \<Rightarrow> num" where
  "va_encode_args [] = Num.One"
| "va_encode_args (x # xs) = Num.Bit0 (va_pair (va_encode_arg x) (va_encode_args xs))"

definition va_pack_slot :: SimpleCtype where
  "va_pack_slot = CT_alias ''$qcp.va_args'' 0"

definition va_sig :: "FunAssertion.SL.FuncSig \<Rightarrow> FunAssertion.SL.FuncSig" where
  "va_sig s = (va_pack_slot # fst s, snd s)"

definition va_params :: "va_arg list \<Rightarrow> int list \<Rightarrow> int list" where
  "va_params args xs = int (nat_of_num (va_encode_args args)) # xs"

definition HoareVaFun :: "FunAssertion.SL.FuncSig \<Rightarrow>
    (va_arg list \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.expr) \<Rightarrow>
    (va_arg list \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.RetType \<Rightarrow> FunAssertion.SL.expr) \<Rightarrow>
    FunAssertion.SL.FunSem \<Rightarrow> FunAssertion.SL.expr" where
  "HoareVaFun s P Q F = {st. FunAssertion.SL.FunSem_wf (va_sig s) F \<and>
    (\<forall>args xs. FunAssertion.SL.ParamTuple_wf (fst s) xs \<longrightarrow>
     st \<in> FunAssertion.SL.HoareExpr (P args xs)
       (FunAssertion.SL.normalize_FunSem (va_sig s) F (va_params args xs)) (Q args xs))}"

definition va_cursor :: "int \<Rightarrow> va_arg list \<Rightarrow> int \<Rightarrow> FunAssertion.SL.expr" where
  "va_cursor ap args k = {st. FunAssertion.SL.st_mem st = single_byte_mem (-ap - 1)
    (int (nat_of_num (va_pair (va_encode_args args) (va_Z k))))}"

definition va_spent :: "int \<Rightarrow> va_arg list \<Rightarrow> int \<Rightarrow> FunAssertion.SL.expr" where
  "va_spent ap args k = {st. FunAssertion.SL.st_mem st = single_byte_mem (-ap - 1)
    (- int (nat_of_num (va_pair (va_encode_args args) (va_Z k))))}"

definition va_inactive :: "int \<Rightarrow> FunAssertion.SL.expr" where
  "va_inactive ap = {st. FunAssertion.SL.st_mem st = single_byte_mem (-ap - 1) 0}"

lemma va_cell_inj: "single_byte_mem a x = single_byte_mem a y \<Longrightarrow> x = y"
  by (drule fun_cong[where x=a], simp add: single_byte_mem_def)

lemma va_spent_not_cursor:
  "st \<in> va_spent ap args k \<Longrightarrow> st \<notin> va_cursor ap args' k'"
  unfolding va_spent_def va_cursor_def
  apply (simp only: mem_Collect_eq)
  apply (intro notI, drule va_cell_inj)
  using nat_of_num_pos[of "va_pair (va_encode_args args) (va_Z k)"] by linarith

lemma va_spent_not_inactive:
  "st \<in> va_spent ap args k \<Longrightarrow> st \<notin> va_inactive ap"
  unfolding va_spent_def va_inactive_def
  apply (simp only: mem_Collect_eq)
  apply (intro notI, drule va_cell_inj)
  by (simp add: nat_of_num_neq_0)

lemma va_params_wf:
  "FunAssertion.SL.ParamTuple_wf (fst (va_sig s)) (va_params args xs) =
   FunAssertion.SL.ParamTuple_wf (fst s) xs"
  by (simp add: va_params_def va_sig_def FunAssertion.SL.ParamTuple_wf_def)

end
