theory CArch
  imports "./Support/Integer_Representation" AUXLib.EqDec
begin

text \<open>Main mirror theory for @{file "../../Rocq/SeparationLogic/CArch.v"}.\<close>

locale CArch_Operations =
  fixes ptr_size :: nat
    and ptr_align :: int
    and addr_max_unsigned :: int

locale CArchSig = CArch_Operations ptr_size ptr_align addr_max_unsigned
  for ptr_size :: nat and ptr_align :: int and addr_max_unsigned :: int +
  assumes ptr_size_pos: "0 < int ptr_size"
    and ptr_align_power_two: "\<exists>k::nat. ptr_align = 2 ^ k"
    and addr_max_unsigned_nonneg: "0 \<le> addr_max_unsigned"
    and addr_max_unsigned_fits_ptr: "addr_max_unsigned < 2 ^ (8 * ptr_size)"

context CArchSig
begin

lemma ptr_align_pos: "0 < ptr_align"
  using ptr_align_power_two by auto

end


context CArch_Operations
begin

definition ptr_size_Z :: int where
  "ptr_size_Z = int ptr_size"

definition ptr_width_Z :: int where
  "ptr_width_Z = 8 * ptr_size_Z"

definition aligned :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "aligned alignment p \<longleftrightarrow> p mod alignment = 0"

definition valid_addr_range :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "valid_addr_range p len \<longleftrightarrow>
    0 \<le> p \<and> 0 \<le> len \<and> p + len - 1 \<le> addr_max_unsigned"

definition valid_object :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "valid_object p len alignment \<longleftrightarrow>
    valid_addr_range p len \<and> aligned alignment p"

definition valid_ptr_value :: "int \<Rightarrow> bool" where
  "valid_ptr_value value \<longleftrightarrow> 0 \<le> value \<and> value \<le> addr_max_unsigned"

end

context CArchSig
begin

lemma valid_ptr_value_range:
  "valid_ptr_value v \<Longrightarrow> 0 \<le> v \<and> v < 2 ^ (8 * ptr_size)"
  using addr_max_unsigned_fits_ptr unfolding valid_ptr_value_def by auto

lemma aligned_weaken:
  assumes "0 < a" "0 < b" "a dvd b" "aligned b p"
  shows "aligned a p"
  using assms unfolding aligned_def
  by (meson dvd_trans dvd_eq_mod_eq_0)

end

locale Arch32
begin

definition ptr_size :: nat where "ptr_size = 4"
definition ptr_align :: int where "ptr_align = 4"
definition addr_max_unsigned :: int where "addr_max_unsigned = Int.max_unsigned"
definition ptr_size_Z :: int where "ptr_size_Z = int ptr_size"
definition ptr_width_Z :: int where "ptr_width_Z = 8 * ptr_size_Z"
definition aligned :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "aligned alignment p \<longleftrightarrow> p mod alignment = 0"

lemma ptr_size_pos: "0 < ptr_size_Z"
  by (simp add: ptr_size_Z_def ptr_size_def)

lemma ptr_size_32_or_64: "ptr_size = 4 \<or> ptr_size = 8"
  by (simp add: ptr_size_def)

lemma ptr_align_pos: "0 < ptr_align"
  by (simp add: ptr_align_def)

lemma ptr_aligned_aligned_4:
  "aligned ptr_align x \<Longrightarrow> x mod 4 = 0"
  by (simp add: aligned_def ptr_align_def)

lemma addr_max_unsigned_ge_7: "7 \<le> addr_max_unsigned"
  by (simp add: addr_max_unsigned_def Int.max_unsigned_def Int.modulus_def)

lemma ptr_size_fits_addr: "ptr_size_Z - 1 \<le> addr_max_unsigned"
  by (simp add: ptr_size_Z_def ptr_size_def addr_max_unsigned_def
      Int.max_unsigned_def Int.modulus_def)

lemma int_max_fits_addr: "Int.max_unsigned \<le> addr_max_unsigned"
  by (simp add: addr_max_unsigned_def)

definition valid_addr_range :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "valid_addr_range p len \<longleftrightarrow>
    0 \<le> p \<and> 0 \<le> len \<and> p + len - 1 \<le> addr_max_unsigned"

definition valid_object :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "valid_object p len alignment \<longleftrightarrow>
    valid_addr_range p len \<and> aligned alignment p"

definition valid_ptr_value :: "int \<Rightarrow> bool" where
  "valid_ptr_value value \<longleftrightarrow> 0 \<le> value \<and> value \<le> addr_max_unsigned"

end

locale Arch64
begin

definition ptr_size :: nat where "ptr_size = 8"
definition ptr_align :: int where "ptr_align = 8"
definition addr_max_unsigned :: int where "addr_max_unsigned = Int64.max_unsigned"
definition ptr_size_Z :: int where "ptr_size_Z = int ptr_size"
definition ptr_width_Z :: int where "ptr_width_Z = 8 * ptr_size_Z"
definition aligned :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "aligned alignment p \<longleftrightarrow> p mod alignment = 0"

lemma ptr_size_pos: "0 < ptr_size_Z"
  by (simp add: ptr_size_Z_def ptr_size_def)

lemma ptr_size_32_or_64: "ptr_size = 4 \<or> ptr_size = 8"
  by (simp add: ptr_size_def)

lemma ptr_align_pos: "0 < ptr_align"
  by (simp add: ptr_align_def)

lemma ptr_aligned_aligned_4:
  assumes "aligned ptr_align x"
  shows "x mod 4 = 0"
proof -
  from assms have eight_x: "8 dvd x"
    by (simp add: aligned_def ptr_align_def dvd_eq_mod_eq_0)
  have four_eight: "(4::int) dvd 8" by simp
  have "4 dvd x" by (rule dvd_trans[OF four_eight eight_x])
  then show ?thesis by (simp add: dvd_eq_mod_eq_0)
qed

lemma addr_max_unsigned_ge_7: "7 \<le> addr_max_unsigned"
  by (simp add: addr_max_unsigned_def Int64.max_unsigned_def Int64.modulus_def)

lemma ptr_size_fits_addr: "ptr_size_Z - 1 \<le> addr_max_unsigned"
  by (simp add: ptr_size_Z_def ptr_size_def addr_max_unsigned_def
      Int64.max_unsigned_def Int64.modulus_def)

lemma int_max_fits_addr: "Int.max_unsigned \<le> addr_max_unsigned"
  by (simp add: addr_max_unsigned_def Int.max_unsigned_def Int.modulus_def Int64.max_unsigned_def Int64.modulus_def)

definition valid_addr_range :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "valid_addr_range p len \<longleftrightarrow>
    0 \<le> p \<and> 0 \<le> len \<and> p + len - 1 \<le> addr_max_unsigned"

definition valid_object :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "valid_object p len alignment \<longleftrightarrow>
    valid_addr_range p len \<and> aligned alignment p"

definition valid_ptr_value :: "int \<Rightarrow> bool" where
  "valid_ptr_value value \<longleftrightarrow> 0 \<le> value \<and> value \<le> addr_max_unsigned"

end

interpretation Arch32_instance: CArchSig
  Arch32.ptr_size Arch32.ptr_align Arch32.addr_max_unsigned
  apply unfold_locales
  subgoal by (simp add: Arch32.ptr_size_def)
  subgoal by (rule exI[where x=2]) (simp add: Arch32.ptr_align_def)
  subgoal by (simp add: Arch32.addr_max_unsigned_def Int.max_unsigned_def Int.modulus_def)
  subgoal by (simp add: Arch32.ptr_size_def Arch32.addr_max_unsigned_def Int.max_unsigned_def Int.modulus_def)
  done

interpretation Arch64_instance: CArchSig
  Arch64.ptr_size Arch64.ptr_align Arch64.addr_max_unsigned
  apply unfold_locales
  subgoal by (simp add: Arch64.ptr_size_def)
  subgoal by (rule exI[where x=3]) (simp add: Arch64.ptr_align_def)
  subgoal by (simp add: Arch64.addr_max_unsigned_def Int64.max_unsigned_def Int64.modulus_def)
  subgoal by (simp add: Arch64.ptr_size_def Arch64.addr_max_unsigned_def Int64.max_unsigned_def Int64.modulus_def)
  done


fun byte_vector_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "byte_vector_eqm 0 [] [] = True"
| "byte_vector_eqm (Suc n) (x # xs) (y # ys) =
    (Byte.eqm x y \<and> byte_vector_eqm n xs ys)"
| "byte_vector_eqm _ _ _ = False"

locale CEndian_Operations =
  fixes n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
begin

abbreviation bytes_eqm where "bytes_eqm \<equiv> byte_vector_eqm"

definition merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "merge_n_bytes n bytes v \<longleftrightarrow>
    vector_wf n bytes \<and> v mod (2 ^ (8 * n)) = n_bytes_to_Z n bytes"

definition merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_short x y v \<longleftrightarrow> merge_n_bytes 2 [x,y] v"

definition merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int a b c d v \<longleftrightarrow> merge_n_bytes 4 [a,b,c,d] v"

definition merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
    int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int64 a b c d e f g h v \<longleftrightarrow> merge_n_bytes 8 [a,b,c,d,e,f,g,h] v"

end

locale CEndianSig = CEndian_Operations n_bytes_to_Z Z_to_n_bytes
  for n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list" +
  assumes eqm_bytes_to_Z_eq:
      "vector_wf n xs \<Longrightarrow> vector_wf n ys \<Longrightarrow>
       byte_vector_eqm n xs ys \<Longrightarrow> n_bytes_to_Z n xs = n_bytes_to_Z n ys"
    and Z_to_n_bytes_to_Z:
      "n_bytes_to_Z n (Z_to_n_bytes v n) = v mod (2 ^ (8 * n))"
    and n_bytes_to_Z_single: "n_bytes_to_Z 1 [x] = x mod 256"
    and Z_to_n_bytes_wf: "vector_wf n (Z_to_n_bytes v n)"

locale CEndianSig_Internal =
  fixes bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and merge_int64 ::
      "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
       int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
  assumes eqm_bytes_to_Z_eq:
      "vector_wf n v1 \<Longrightarrow> vector_wf n v2 \<Longrightarrow>
       bytes_eqm n v1 v2 \<Longrightarrow> n_bytes_to_Z n v1 = n_bytes_to_Z n v2"
    and bytes_eqm_wf_left:
      "bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v1"
    and bytes_eqm_wf_right:
      "bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v2"
    and Z_to_n_bytes_to_Z:
      "n_bytes_to_Z len (Z_to_n_bytes value len) =
       value mod (2 ^ (8 * len))"
    and Z_to_n_bytes_wf:
      "vector_wf len (Z_to_n_bytes value len)"
    and merge_n_bytes_self:
      "vector_wf n values \<Longrightarrow>
       merge_n_bytes n values (n_bytes_to_Z n values)"
    and merge_n_bytes_wf:
      "merge_n_bytes n values value \<Longrightarrow> vector_wf n values"
    and merge_byte_equiv_merge_n_bytes:
      "Byte.eqm x y \<longleftrightarrow> merge_n_bytes 1 [x] y"
    and merge_short_equiv_merge_n_bytes:
      "merge_short x1 x2 y \<longleftrightarrow> merge_n_bytes 2 [x1,x2] y"
    and merge_int_equiv_merge_n_bytes:
      "merge_int x1 x2 x3 x4 y \<longleftrightarrow>
       merge_n_bytes 4 [x1,x2,x3,x4] y"
    and merge_int64_equiv_merge_n_bytes:
      "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
       merge_n_bytes 8 [x1,x2,x3,x4,x5,x6,x7,x8] y"
    and merge_short_eqm:
      "Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
       merge_short x1 x2 value \<Longrightarrow> merge_short y1 y2 value"
    and merge_int_eqm:
      "Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
       Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
       merge_int x1 x2 x3 x4 value \<Longrightarrow> merge_int y1 y2 y3 y4 value"
    and merge_int64_eqm:
      "Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
       Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
       Byte.eqm x5 y5 \<Longrightarrow> Byte.eqm x6 y6 \<Longrightarrow>
       Byte.eqm x7 y7 \<Longrightarrow> Byte.eqm x8 y8 \<Longrightarrow>
       merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
       merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 value"
    and merge_short_value_eqm:
      "value mod (2^16) = value' mod (2^16) \<Longrightarrow>
       merge_short x1 x2 value \<Longrightarrow> merge_short x1 x2 value'"
    and merge_int_value_eqm:
      "value mod (2^32) = value' mod (2^32) \<Longrightarrow>
       merge_int x1 x2 x3 x4 value \<Longrightarrow> merge_int x1 x2 x3 x4 value'"
    and merge_int64_value_eqm:
      "value mod (2^64) = value' mod (2^64) \<Longrightarrow>
       merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
       merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value'"

lemma radix_power_suc:
  "(2::int) ^ (8 * Suc n) = 256 * 2 ^ (8*n)"
  by (simp add: power_add)

lemma mod_radix_split_low:
  fixes v :: int
  shows "v mod (int (256::nat) * int ((2::nat)^(8*n))) =
    int (256::nat) *
      (v div int (256::nat) mod int ((2::nat)^(8*n))) +
    v mod int (256::nat)"
  using mod_mult2_eq' [where a = "v" and m = "256::nat"
    and n = "(2::nat)^(8*n)"]
  by assumption

lemma mod_radix_split_high:
  fixes v :: int
  shows "v mod (int ((2::nat)^(8*n)) * int (256::nat)) =
    int ((2::nat)^(8*n)) *
      (v div int ((2::nat)^(8*n)) mod int (256::nat)) +
    v mod int ((2::nat)^(8*n))"
  using mod_mult2_eq' [where a = "v" and m = "(2::nat)^(8*n)"
    and n = "256::nat"]
  by assumption

locale BigEndian
begin

fun bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "bytes_eqm 0 [] [] = True"
| "bytes_eqm (Suc n) (x # xs) (y # ys) =
    (Byte.eqm x y \<and> bytes_eqm n xs ys)"
| "bytes_eqm _ _ _ = False"

lemma bytes_eqm_wf_left:
  assumes related: "bytes_eqm n xs ys"
  shows "vector_wf n xs"
  using related
proof (induction n arbitrary: xs ys)
  case 0
  then show ?case
    by (cases xs; cases ys; simp_all add: vector_wf_def)
next
  case (Suc n)
  then obtain x xs' where xs: "xs = x # xs'"
    by (cases xs) auto
  from Suc.prems xs obtain y ys' where ys: "ys = y # ys'"
    by (cases ys) auto
  from Suc.prems xs ys have tail: "bytes_eqm n xs' ys'"
    by simp
  from Suc.IH[OF tail] show ?case
    unfolding xs by (simp add: vector_wf_def)
qed

lemma bytes_eqm_wf_right:
  assumes related: "bytes_eqm n xs ys"
  shows "vector_wf n ys"
  using related
proof (induction n arbitrary: xs ys)
  case 0
  then show ?case
    by (cases xs; cases ys; simp_all add: vector_wf_def)
next
  case (Suc n)
  then obtain x xs' where xs: "xs = x # xs'"
    by (cases xs) auto
  from Suc.prems xs obtain y ys' where ys: "ys = y # ys'"
    by (cases ys) auto
  from Suc.prems xs ys have tail: "bytes_eqm n xs' ys'"
    by simp
  from Suc.IH[OF tail] show ?case
    unfolding ys by (simp add: vector_wf_def)
qed

fun n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int" where
  "n_bytes_to_Z 0 [] = 0"
| "n_bytes_to_Z (Suc n) (b # bs) =
    (b mod 256) * (2 ^ (8 * n)) + n_bytes_to_Z n bs"
| "n_bytes_to_Z _ _ = 0"

fun encode_bytes :: "int list \<Rightarrow> int" where
  "encode_bytes [] = 0"
| "encode_bytes (b # bs) = (b mod 256) * (2 ^ (8 * length bs)) + encode_bytes bs"

lemma n_bytes_to_Z_wf:
  "vector_wf n bs \<Longrightarrow> n_bytes_to_Z n bs = encode_bytes bs"
  unfolding vector_wf_def
proof (induction bs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  then obtain m where n_shape: "n = Suc m" by (cases n; auto)
  from Cons.prems n_shape have length_shape: "length bs = m" by simp
  show ?case unfolding n_shape using Cons.IH[of m] length_shape by simp
qed

fun Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list" where
  "Z_to_n_bytes value 0 = []"
| "Z_to_n_bytes value (Suc n) =
    ((value div (2 ^ (8 * n))) mod 256) # Z_to_n_bytes value n"

lemma n_bytes_to_Z_cons:
  "n_bytes_to_Z (Suc n) (b # values) =
   (b mod 256) * (2 ^ (8 * n)) + n_bytes_to_Z n values"
  by simp

lemma Z_to_n_bytes_succ:
  "Z_to_n_bytes value (Suc len) =
   ((value div (2 ^ (8 * len))) mod 256) # Z_to_n_bytes value len"
  by simp

lemma Z_to_n_bytes_wf [simp]:
  "vector_wf len (Z_to_n_bytes v len)"
proof (induction len arbitrary: v)
  case 0
  then show ?case by (simp add: vector_wf_def)
next
  case (Suc len)
  then show ?case by (simp add: vector_wf_def)
qed

definition merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "merge_n_bytes n values value \<longleftrightarrow>
    vector_wf n values \<and> value mod (2 ^ (8 * n)) = n_bytes_to_Z n values"

definition merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_short x1 x2 value \<longleftrightarrow>
    value mod (2^16) = (x1 mod 256) * (2^8) + x2 mod 256"

definition merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int x1 x2 x3 x4 value \<longleftrightarrow>
    value mod (2^32) =
      (x1 mod 256) * (2^24) + (x2 mod 256) * (2^16) +
      (x3 mod 256) * (2^8) + x4 mod 256"

definition merge_int64 ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
   int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<longleftrightarrow>
    value mod (2^64) =
      (x1 mod 256) * (2^56) + (x2 mod 256) * (2^48) +
      (x3 mod 256) * (2^40) + (x4 mod 256) * (2^32) +
      (x5 mod 256) * (2^24) + (x6 mod 256) * (2^16) +
      (x7 mod 256) * (2^8) + x8 mod 256"

lemma eqm_bytes_to_Z_eq:
  assumes left_wf: "vector_wf n xs" and right_wf: "vector_wf n ys"
    and related: "bytes_eqm n xs ys"
  shows "n_bytes_to_Z n xs = n_bytes_to_Z n ys"
  using left_wf right_wf related
proof (induction n arbitrary: xs ys)
  case 0
  then show ?case by (simp add: vector_wf_def)
next
  case (Suc n)
  then obtain x xt y yt where shapes: "xs = x # xt" "ys = y # yt"
    by (cases xs; cases ys; auto simp: vector_wf_def)
  from Suc.prems shapes have heads: "Byte.eqm x y"
    and tails: "bytes_eqm n xt yt"
    and left_tail: "vector_wf n xt" and right_tail: "vector_wf n yt"
    by (simp_all add: vector_wf_def)
  have head_mod: "x mod 256 = y mod 256"
    using heads by (simp add: Byte_eqm_mod Byte.modulus_def)
  have tail_value: "n_bytes_to_Z n xt = n_bytes_to_Z n yt"
    by (rule Suc.IH[OF left_tail right_tail tails])
  show ?case unfolding shapes by (simp add: head_mod tail_value)
qed

lemma Z_to_n_bytes_to_Z:
  "n_bytes_to_Z len (Z_to_n_bytes v len) = v mod (2 ^ (8*len))"
proof (induction len arbitrary: v)
  case 0
  then show ?case by simp
next
  case (Suc len)
  let ?B = "(2::int) ^ (8*len)"
  have cast: "?B = int ((2::nat)^(8*len))" by simp
  have tail:
    "n_bytes_to_Z len (Z_to_n_bytes v len) = v mod ?B"
    by (rule Suc.IH)
  have result:
    "n_bytes_to_Z (Suc len) (Z_to_n_bytes v (Suc len)) =
     (v div ?B mod 256) * ?B + v mod ?B"
    using tail by simp
  have split_raw:
    "v mod (int ((2::nat)^(8*len)) * int (256::nat)) =
     int ((2::nat)^(8*len)) *
       (v div int ((2::nat)^(8*len)) mod int (256::nat)) +
     v mod int ((2::nat)^(8*len))"
    by (rule mod_radix_split_high)
  have split:
    "v mod (?B * 256) = ?B * (v div ?B mod 256) + v mod ?B"
    unfolding cast using split_raw by (simp only: of_nat_numeral)
  show ?case using result split radix_power_suc[of len]
    by (simp add: mult.commute)
qed

lemma n_bytes_to_Z_range:
  assumes wf: "vector_wf n input_bytes"
  shows "0 \<le> n_bytes_to_Z n input_bytes \<and>
    n_bytes_to_Z n input_bytes < (2::int) ^ (8 * n)"
  using wf
proof (induction n arbitrary: input_bytes)
  case 0
  then show ?case by (simp add: vector_wf_def)
next
  case (Suc n)
  then obtain b bs where shape: "input_bytes = b # bs"
    by (cases input_bytes; auto simp: vector_wf_def)
  from Suc.prems shape have tail_wf: "vector_wf n bs"
    by (simp add: vector_wf_def)
  from Suc.IH[OF tail_wf] have tail_range:
    "0 \<le> n_bytes_to_Z n bs \<and> n_bytes_to_Z n bs < (2::int) ^ (8*n)" .
  have byte_range: "0 \<le> b mod 256 \<and> b mod 256 < 256" by simp
  from tail_range have tail_lo: "0 \<le> n_bytes_to_Z n bs"
    and tail_hi: "n_bytes_to_Z n bs < (2::int) ^ (8*n)" by blast+
  from byte_range have byte_lo: "0 \<le> b mod 256"
    and byte_hi: "b mod 256 < 256" by blast+
  have radix_pos: "0 < (2::int) ^ (8*n)" by simp
  have radix_suc: "(2::int) ^ (8 * Suc n) = 256 * (2 ^ (8*n))"
    by (simp add: power_add)
  have byte_le: "b mod 256 \<le> 255" using byte_range by linarith
  have scaled_le:
    "(b mod 256) * (2::int) ^ (8*n) \<le> 255 * (2 ^ (8*n))"
    by (rule mult_right_mono[OF byte_le]) (use radix_pos in simp)
  have equation:
    "n_bytes_to_Z (Suc n) (b # bs) =
     (b mod 256) * (2 ^ (8*n)) + n_bytes_to_Z n bs"
    by simp
  show ?case unfolding shape equation
  proof
    show "0 \<le> b mod 256 * (2::int) ^ (8*n) + n_bytes_to_Z n bs"
      using byte_lo tail_lo radix_pos
      by (intro add_nonneg_nonneg mult_nonneg_nonneg) simp_all
  next
    show "b mod 256 * (2::int) ^ (8*n) + n_bytes_to_Z n bs <
      2 ^ (8 * Suc n)"
    proof -
      have "b mod 256 * (2::int) ^ (8*n) + n_bytes_to_Z n bs
          \<le> 255 * (2 ^ (8*n)) + n_bytes_to_Z n bs"
        using scaled_le by simp
      also have "... < 255 * (2 ^ (8*n)) + 2 ^ (8*n)"
        using tail_hi by simp
      also have "... = 256 * (2 ^ (8*n))" by (simp add: algebra_simps)
      also have "... = 2 ^ (8 * Suc n)" using radix_suc by simp
      finally show ?thesis .
    qed
  qed
qed

lemma merge_n_bytes_self:
  assumes wf: "vector_wf n values"
  shows "merge_n_bytes n values (n_bytes_to_Z n values)"
  using n_bytes_to_Z_range[OF wf] wf
  by (auto simp: merge_n_bytes_def mod_pos_pos_trivial)

lemma merge_byte_equiv_merge_n_bytes:
  "Byte.eqm x y \<longleftrightarrow> merge_n_bytes 1 [x] y"
proof -
  have encoded: "n_bytes_to_Z 1 [x] = x mod 256"
  proof -
    have equation:
      "n_bytes_to_Z (Suc 0) (x # []) =
       (x mod 256) * (2 ^ (8 * 0)) + n_bytes_to_Z 0 []"
      by (rule n_bytes_to_Z_cons)
    show ?thesis using equation by simp
  qed
  have wf_one: "vector_wf 1 [x]" by (simp add: vector_wf_def)
  have modulus_one: "(2::int) ^ (8 * (1::nat)) = 256" by simp
  show ?thesis
    unfolding Byte_eqm_mod Byte.modulus_def merge_n_bytes_def encoded
    apply (simp only: wf_one modulus_one)
    by (simp add: eq_commute)
qed

lemma merge_short_equiv_merge_n_bytes:
  "merge_short x1 x2 y \<longleftrightarrow> merge_n_bytes 2 [x1,x2] y"
proof -
  have wf: "vector_wf 2 [x1,x2]" by (simp add: vector_wf_def)
  have encoded:
    "n_bytes_to_Z 2 [x1,x2] = (x1 mod 256) * (2^8) + x2 mod 256"
    using n_bytes_to_Z_wf[OF wf]
    by (simp add: encode_bytes.simps)
  show ?thesis unfolding merge_short_def merge_n_bytes_def
    using wf encoded by simp
qed

lemma merge_int_equiv_merge_n_bytes:
  "merge_int x1 x2 x3 x4 y \<longleftrightarrow>
   merge_n_bytes 4 [x1,x2,x3,x4] y"
proof -
  have wf: "vector_wf 4 [x1,x2,x3,x4]" by (simp add: vector_wf_def)
  note raw = n_bytes_to_Z_wf[OF wf]
  have encoded:
    "n_bytes_to_Z 4 [x1,x2,x3,x4] =
      (x1 mod 256) * (2^24) + (x2 mod 256) * (2^16) +
      (x3 mod 256) * (2^8) + x4 mod 256"
    using raw by (simp add: encode_bytes.simps add.assoc)
  show ?thesis unfolding merge_int_def merge_n_bytes_def
    using wf encoded by simp
qed

lemma merge_int64_equiv_merge_n_bytes:
  "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
   merge_n_bytes 8 [x1,x2,x3,x4,x5,x6,x7,x8] y"
proof -
  have wf: "vector_wf 8 [x1,x2,x3,x4,x5,x6,x7,x8]"
    by (simp add: vector_wf_def)
  have encoded: "n_bytes_to_Z 8 [x1,x2,x3,x4,x5,x6,x7,x8] = (x1 mod 256) * (2^56) + (x2 mod 256) * (2^48) + (x3 mod 256) * (2^40) + (x4 mod 256) * (2^32) + (x5 mod 256) * (2^24) + (x6 mod 256) * (2^16) + (x7 mod 256) * (2^8) + x8 mod 256"
    apply (rule trans[OF n_bytes_to_Z_wf[OF wf]])
    apply (simp add: encode_bytes.simps algebra_simps)
    done
  show ?thesis
    unfolding merge_int64_def merge_n_bytes_def
    apply (subst encoded)
    using wf by simp
qed

lemma merge_short_eqm:
  assumes h1: "Byte.eqm x1 y1" and h2: "Byte.eqm x2 y2"
    and merged: "merge_short x1 x2 value"
  shows "merge_short y1 y2 value"
proof -
  from h1 have m1: "x1 mod 256 = y1 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h2 have m2: "x2 mod 256 = y2 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from merged have source:
    "value mod (2^16) = (x1 mod 256) * (2^8) + x2 mod 256"
    unfolding merge_short_def .
  from source have target:
    "value mod (2^16) = (y1 mod 256) * (2^8) + y2 mod 256"
    unfolding m1 m2 .
  show ?thesis unfolding merge_short_def using target .
qed

lemma merge_int_eqm:
  assumes h1: "Byte.eqm x1 y1" and h2: "Byte.eqm x2 y2"
    and h3: "Byte.eqm x3 y3" and h4: "Byte.eqm x4 y4"
    and merged: "merge_int x1 x2 x3 x4 value"
  shows "merge_int y1 y2 y3 y4 value"
proof -
  from h1 have m1: "x1 mod 256 = y1 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h2 have m2: "x2 mod 256 = y2 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h3 have m3: "x3 mod 256 = y3 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h4 have m4: "x4 mod 256 = y4 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from merged have source:
    "value mod (2^32) =
      (x1 mod 256) * (2^24) + (x2 mod 256) * (2^16) +
      (x3 mod 256) * (2^8) + x4 mod 256"
    unfolding merge_int_def .
  from source have target:
    "value mod (2^32) =
      (y1 mod 256) * (2^24) + (y2 mod 256) * (2^16) +
      (y3 mod 256) * (2^8) + y4 mod 256"
    unfolding m1 m2 m3 m4 .
  show ?thesis unfolding merge_int_def using target .
qed

lemma merge_int64_eqm:
  "Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
   Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
   Byte.eqm x5 y5 \<Longrightarrow> Byte.eqm x6 y6 \<Longrightarrow>
   Byte.eqm x7 y7 \<Longrightarrow> Byte.eqm x8 y8 \<Longrightarrow>
   merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
   merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 value"
proof -
  assume h1: "Byte.eqm x1 y1" and h2: "Byte.eqm x2 y2"
    and h3: "Byte.eqm x3 y3" and h4: "Byte.eqm x4 y4"
    and h5: "Byte.eqm x5 y5" and h6: "Byte.eqm x6 y6"
    and h7: "Byte.eqm x7 y7" and h8: "Byte.eqm x8 y8"
    and merged: "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value"
  from h1 have m1: "x1 mod 256 = y1 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h2 have m2: "x2 mod 256 = y2 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h3 have m3: "x3 mod 256 = y3 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h4 have m4: "x4 mod 256 = y4 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h5 have m5: "x5 mod 256 = y5 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h6 have m6: "x6 mod 256 = y6 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h7 have m7: "x7 mod 256 = y7 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h8 have m8: "x8 mod 256 = y8 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from merged have source:
    "value mod (2^64) =
      (x1 mod 256) * (2^56) + (x2 mod 256) * (2^48) +
      (x3 mod 256) * (2^40) + (x4 mod 256) * (2^32) +
      (x5 mod 256) * (2^24) + (x6 mod 256) * (2^16) +
      (x7 mod 256) * (2^8) + x8 mod 256"
    unfolding merge_int64_def .
  from source have target:
    "value mod (2^64) =
      (y1 mod 256) * (2^56) + (y2 mod 256) * (2^48) +
      (y3 mod 256) * (2^40) + (y4 mod 256) * (2^32) +
      (y5 mod 256) * (2^24) + (y6 mod 256) * (2^16) +
      (y7 mod 256) * (2^8) + y8 mod 256"
    unfolding m1 m2 m3 m4 m5 m6 m7 m8 .
  show ?thesis unfolding merge_int64_def using target .
qed

lemma merge_short_value_eqm:
  assumes mod_eq: "value mod (2^16) = value' mod (2^16)"
    and merged: "merge_short x1 x2 value"
  shows "merge_short x1 x2 value'"
proof -
  from merged have source:
    "value mod (2^16) = (x1 mod 256) * (2^8) + x2 mod 256"
    unfolding merge_short_def .
  show ?thesis unfolding merge_short_def using trans[OF sym[OF mod_eq] source] .
qed

lemma merge_int_value_eqm:
  assumes mod_eq: "value mod (2^32) = value' mod (2^32)"
    and merged: "merge_int x1 x2 x3 x4 value"
  shows "merge_int x1 x2 x3 x4 value'"
proof -
  from merged have source:
    "value mod (2^32) =
      (x1 mod 256) * (2^24) + (x2 mod 256) * (2^16) +
      (x3 mod 256) * (2^8) + x4 mod 256"
    unfolding merge_int_def .
  show ?thesis unfolding merge_int_def using trans[OF sym[OF mod_eq] source] .
qed

lemma merge_int64_value_eqm:
  assumes mod_eq: "value mod (2^64) = value' mod (2^64)"
    and merged: "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value"
  shows "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value'"
proof -
  from merged have source:
    "value mod (2^64) =
      (x1 mod 256) * (2^56) + (x2 mod 256) * (2^48) +
      (x3 mod 256) * (2^40) + (x4 mod 256) * (2^32) +
      (x5 mod 256) * (2^24) + (x6 mod 256) * (2^16) +
      (x7 mod 256) * (2^8) + x8 mod 256"
    unfolding merge_int64_def .
  show ?thesis unfolding merge_int64_def using trans[OF sym[OF mod_eq] source] .
qed

sublocale endian: CEndianSig_Internal bytes_eqm n_bytes_to_Z Z_to_n_bytes
  merge_n_bytes merge_short merge_int merge_int64
proof unfold_locales
  show "\<And>n v1 v2. vector_wf n v1 \<Longrightarrow> vector_wf n v2 \<Longrightarrow>
      bytes_eqm n v1 v2 \<Longrightarrow> n_bytes_to_Z n v1 = n_bytes_to_Z n v2"
    by (blast intro: eqm_bytes_to_Z_eq)
  show "\<And>n v1 v2. bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v1"
    by (rule bytes_eqm_wf_left)
  show "\<And>n v1 v2. bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v2"
    by (rule bytes_eqm_wf_right)
  show "\<And>len value. n_bytes_to_Z len (Z_to_n_bytes value len) =
      value mod 2 ^ (8 * len)"
    by (rule Z_to_n_bytes_to_Z)
  show "\<And>len value. vector_wf len (Z_to_n_bytes value len)"
    by (rule Z_to_n_bytes_wf)
  show "\<And>n values. vector_wf n values \<Longrightarrow>
      merge_n_bytes n values (n_bytes_to_Z n values)"
    by (blast intro: merge_n_bytes_self)
  show "\<And>n values value. merge_n_bytes n values value \<Longrightarrow>
      vector_wf n values"
    by (simp add: merge_n_bytes_def vector_wf_def)
  show "\<And>x y. Byte.eqm x y \<longleftrightarrow> merge_n_bytes 1 [x] y"
    by (rule merge_byte_equiv_merge_n_bytes)
  show "\<And>x1 x2 y. merge_short x1 x2 y \<longleftrightarrow>
      merge_n_bytes 2 [x1, x2] y"
    by (rule merge_short_equiv_merge_n_bytes)
  show "\<And>x1 x2 x3 x4 y. merge_int x1 x2 x3 x4 y \<longleftrightarrow>
      merge_n_bytes 4 [x1, x2, x3, x4] y"
    by (rule merge_int_equiv_merge_n_bytes)
  show "\<And>x1 x2 x3 x4 x5 x6 x7 x8 y.
      merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
      merge_n_bytes 8 [x1, x2, x3, x4, x5, x6, x7, x8] y"
    by (rule merge_int64_equiv_merge_n_bytes)
  show "\<And>x1 y1 x2 y2 value. Byte.eqm x1 y1 \<Longrightarrow>
      Byte.eqm x2 y2 \<Longrightarrow> merge_short x1 x2 value \<Longrightarrow>
      merge_short y1 y2 value"
    by (blast intro: merge_short_eqm)
  show "\<And>x1 y1 x2 y2 x3 y3 x4 y4 value.
      Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
      Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
      merge_int x1 x2 x3 x4 value \<Longrightarrow> merge_int y1 y2 y3 y4 value"
    by (blast intro: merge_int_eqm)
  show "\<And>x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 value.
      Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
      Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
      Byte.eqm x5 y5 \<Longrightarrow> Byte.eqm x6 y6 \<Longrightarrow>
      Byte.eqm x7 y7 \<Longrightarrow> Byte.eqm x8 y8 \<Longrightarrow>
      merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
      merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 value"
    by (blast intro: merge_int64_eqm)
  show "\<And>value value' x1 x2. value mod 2 ^ 16 = value' mod 2 ^ 16 \<Longrightarrow>
      merge_short x1 x2 value \<Longrightarrow> merge_short x1 x2 value'"
    by (blast intro: merge_short_value_eqm)
  show "\<And>value value' x1 x2 x3 x4.
      value mod 2 ^ 32 = value' mod 2 ^ 32 \<Longrightarrow>
      merge_int x1 x2 x3 x4 value \<Longrightarrow> merge_int x1 x2 x3 x4 value'"
    by (blast intro: merge_int_value_eqm)
  show "\<And>value value' x1 x2 x3 x4 x5 x6 x7 x8.
      value mod 2 ^ 64 = value' mod 2 ^ 64 \<Longrightarrow>
      merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
      merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value'"
    by (blast intro: merge_int64_value_eqm)
qed

end

declare BigEndian.bytes_eqm.simps[simp] BigEndian.n_bytes_to_Z.simps[simp]
  BigEndian.encode_bytes.simps[simp] BigEndian.Z_to_n_bytes.simps[simp]
  BigEndian.Z_to_n_bytes_wf[simp]

interpretation BigEndian.endian: CEndianSig_Internal
  BigEndian.bytes_eqm BigEndian.n_bytes_to_Z BigEndian.Z_to_n_bytes
  BigEndian.merge_n_bytes BigEndian.merge_short BigEndian.merge_int BigEndian.merge_int64
proof unfold_locales
  show "\<And>n v1 v2. vector_wf n v1 \<Longrightarrow> vector_wf n v2 \<Longrightarrow>
      BigEndian.bytes_eqm n v1 v2 \<Longrightarrow> BigEndian.n_bytes_to_Z n v1 = BigEndian.n_bytes_to_Z n v2"
    by (blast intro: BigEndian.eqm_bytes_to_Z_eq)
  show "\<And>n v1 v2. BigEndian.bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v1"
    by (rule BigEndian.bytes_eqm_wf_left)
  show "\<And>n v1 v2. BigEndian.bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v2"
    by (rule BigEndian.bytes_eqm_wf_right)
  show "\<And>len value. BigEndian.n_bytes_to_Z len (BigEndian.Z_to_n_bytes value len) =
      value mod 2 ^ (8 * len)"
    by (rule BigEndian.Z_to_n_bytes_to_Z)
  show "\<And>len value. vector_wf len (BigEndian.Z_to_n_bytes value len)"
    by (rule BigEndian.Z_to_n_bytes_wf)
  show "\<And>n values. vector_wf n values \<Longrightarrow>
      BigEndian.merge_n_bytes n values (BigEndian.n_bytes_to_Z n values)"
    by (blast intro: BigEndian.merge_n_bytes_self)
  show "\<And>n values value. BigEndian.merge_n_bytes n values value \<Longrightarrow>
      vector_wf n values"
    by (simp add: BigEndian.merge_n_bytes_def vector_wf_def)
  show "\<And>x y. Byte.eqm x y \<longleftrightarrow> BigEndian.merge_n_bytes 1 [x] y"
    by (rule BigEndian.merge_byte_equiv_merge_n_bytes)
  show "\<And>x1 x2 y. BigEndian.merge_short x1 x2 y \<longleftrightarrow>
      BigEndian.merge_n_bytes 2 [x1, x2] y"
    by (rule BigEndian.merge_short_equiv_merge_n_bytes)
  show "\<And>x1 x2 x3 x4 y. BigEndian.merge_int x1 x2 x3 x4 y \<longleftrightarrow>
      BigEndian.merge_n_bytes 4 [x1, x2, x3, x4] y"
    by (rule BigEndian.merge_int_equiv_merge_n_bytes)
  show "\<And>x1 x2 x3 x4 x5 x6 x7 x8 y.
      BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
      BigEndian.merge_n_bytes 8 [x1, x2, x3, x4, x5, x6, x7, x8] y"
    by (rule BigEndian.merge_int64_equiv_merge_n_bytes)
  show "\<And>x1 y1 x2 y2 value. Byte.eqm x1 y1 \<Longrightarrow>
      Byte.eqm x2 y2 \<Longrightarrow> BigEndian.merge_short x1 x2 value \<Longrightarrow>
      BigEndian.merge_short y1 y2 value"
    by (blast intro: BigEndian.merge_short_eqm)
  show "\<And>x1 y1 x2 y2 x3 y3 x4 y4 value.
      Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
      Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
      BigEndian.merge_int x1 x2 x3 x4 value \<Longrightarrow> BigEndian.merge_int y1 y2 y3 y4 value"
    by (blast intro: BigEndian.merge_int_eqm)
  show "\<And>x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 value.
      Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
      Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
      Byte.eqm x5 y5 \<Longrightarrow> Byte.eqm x6 y6 \<Longrightarrow>
      Byte.eqm x7 y7 \<Longrightarrow> Byte.eqm x8 y8 \<Longrightarrow>
      BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
      BigEndian.merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 value"
    by (blast intro: BigEndian.merge_int64_eqm)
  show "\<And>value value' x1 x2. value mod 2 ^ 16 = value' mod 2 ^ 16 \<Longrightarrow>
      BigEndian.merge_short x1 x2 value \<Longrightarrow> BigEndian.merge_short x1 x2 value'"
    by (blast intro: BigEndian.merge_short_value_eqm)
  show "\<And>value value' x1 x2 x3 x4.
      value mod 2 ^ 32 = value' mod 2 ^ 32 \<Longrightarrow>
      BigEndian.merge_int x1 x2 x3 x4 value \<Longrightarrow> BigEndian.merge_int x1 x2 x3 x4 value'"
    by (blast intro: BigEndian.merge_int_value_eqm)
  show "\<And>value value' x1 x2 x3 x4 x5 x6 x7 x8.
      value mod 2 ^ 64 = value' mod 2 ^ 64 \<Longrightarrow>
      BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
      BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value'"
    by (blast intro: BigEndian.merge_int64_value_eqm)
qed

locale LittleEndian
begin

fun bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "bytes_eqm 0 [] [] = True"
| "bytes_eqm (Suc n) (x # xs) (y # ys) =
    (Byte.eqm x y \<and> bytes_eqm n xs ys)"
| "bytes_eqm _ _ _ = False"

lemma bytes_eqm_wf_left:
  assumes related: "bytes_eqm n xs ys"
  shows "vector_wf n xs"
  using related
proof (induction n arbitrary: xs ys)
  case 0
  then show ?case
    by (cases xs; cases ys; simp_all add: vector_wf_def)
next
  case (Suc n)
  then obtain x xs' where xs: "xs = x # xs'"
    by (cases xs) auto
  from Suc.prems xs obtain y ys' where ys: "ys = y # ys'"
    by (cases ys) auto
  from Suc.prems xs ys have tail: "bytes_eqm n xs' ys'"
    by simp
  from Suc.IH[OF tail] show ?case
    unfolding xs by (simp add: vector_wf_def)
qed

lemma bytes_eqm_wf_right:
  assumes related: "bytes_eqm n xs ys"
  shows "vector_wf n ys"
  using related
proof (induction n arbitrary: xs ys)
  case 0
  then show ?case
    by (cases xs; cases ys; simp_all add: vector_wf_def)
next
  case (Suc n)
  then obtain x xs' where xs: "xs = x # xs'"
    by (cases xs) auto
  from Suc.prems xs obtain y ys' where ys: "ys = y # ys'"
    by (cases ys) auto
  from Suc.prems xs ys have tail: "bytes_eqm n xs' ys'"
    by simp
  from Suc.IH[OF tail] show ?case
    unfolding ys by (simp add: vector_wf_def)
qed

fun n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int" where
  "n_bytes_to_Z 0 [] = 0"
| "n_bytes_to_Z (Suc n) (b # bs) =
    b mod 256 + 256 * n_bytes_to_Z n bs"
| "n_bytes_to_Z _ _ = 0"

fun encode_bytes :: "int list \<Rightarrow> int" where
  "encode_bytes [] = 0"
| "encode_bytes (b # bs) = b mod 256 + 256 * encode_bytes bs"

lemma n_bytes_to_Z_wf:
  "vector_wf n bs \<Longrightarrow> n_bytes_to_Z n bs = encode_bytes bs"
  unfolding vector_wf_def
proof (induction bs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  then obtain m where n_shape: "n = Suc m" by (cases n; auto)
  from Cons.prems n_shape have length_shape: "length bs = m" by simp
  show ?case unfolding n_shape using Cons.IH[of m] length_shape by simp
qed

fun Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list" where
  "Z_to_n_bytes value 0 = []"
| "Z_to_n_bytes value (Suc n) =
    (value mod 256) # Z_to_n_bytes (value div 256) n"

lemma Z_to_n_bytes_wf [simp]:
  "vector_wf len (Z_to_n_bytes v len)"
proof (induction len arbitrary: v)
  case 0
  then show ?case by (simp add: vector_wf_def)
next
  case (Suc len)
  then show ?case by (simp add: vector_wf_def)
qed

definition merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "merge_n_bytes n values value \<longleftrightarrow>
    vector_wf n values \<and> value mod (2 ^ (8 * n)) = n_bytes_to_Z n values"

definition merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_short x1 x2 value \<longleftrightarrow>
    value mod (2^16) = x1 mod 256 + (x2 mod 256) * (2^8)"

definition merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int x1 x2 x3 x4 value \<longleftrightarrow>
    value mod (2^32) =
      x1 mod 256 + (x2 mod 256) * (2^8) +
      (x3 mod 256) * (2^16) + (x4 mod 256) * (2^24)"

definition merge_int64 ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
   int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<longleftrightarrow>
    value mod (2^64) =
      x1 mod 256 + (x2 mod 256) * (2^8) +
      (x3 mod 256) * (2^16) + (x4 mod 256) * (2^24) +
      (x5 mod 256) * (2^32) + (x6 mod 256) * (2^40) +
      (x7 mod 256) * (2^48) + (x8 mod 256) * (2^56)"

lemma n_bytes_to_Z_cons:
  "n_bytes_to_Z (Suc n) (b # values) =
   b mod 256 + 256 * n_bytes_to_Z n values"
  by simp

lemma eqm_bytes_to_Z_eq:
  assumes left_wf: "vector_wf n xs" and right_wf: "vector_wf n ys"
    and related: "bytes_eqm n xs ys"
  shows "n_bytes_to_Z n xs = n_bytes_to_Z n ys"
  using left_wf right_wf related
proof (induction n arbitrary: xs ys)
  case 0
  then show ?case by (simp add: vector_wf_def)
next
  case (Suc n)
  then obtain x xt y yt where shapes: "xs = x # xt" "ys = y # yt"
    by (cases xs; cases ys; auto simp: vector_wf_def)
  from Suc.prems shapes have heads: "Byte.eqm x y"
    and tails: "bytes_eqm n xt yt"
    and left_tail: "vector_wf n xt" and right_tail: "vector_wf n yt"
    by (simp_all add: vector_wf_def)
  have head_mod: "x mod 256 = y mod 256"
    using heads by (simp add: Byte_eqm_mod Byte.modulus_def)
  have tail_value: "n_bytes_to_Z n xt = n_bytes_to_Z n yt"
    by (rule Suc.IH[OF left_tail right_tail tails])
  show ?case unfolding shapes by (simp add: head_mod tail_value)
qed

lemma Z_to_n_bytes_to_Z:
  "n_bytes_to_Z len (Z_to_n_bytes v len) = v mod (2 ^ (8*len))"
proof (induction len arbitrary: v)
  case 0
  then show ?case by simp
next
  case (Suc len)
  let ?B = "(2::int) ^ (8*len)"
  have cast: "?B = int ((2::nat)^(8*len))" by simp
  have tail:
    "n_bytes_to_Z len (Z_to_n_bytes (v div 256) len) =
     (v div 256) mod ?B"
    by (rule Suc.IH)
  have result:
    "n_bytes_to_Z (Suc len) (Z_to_n_bytes v (Suc len)) =
     v mod 256 + 256 * (v div 256 mod ?B)"
    using tail by simp
  have split_raw:
    "v mod (int (256::nat) * int ((2::nat)^(8*len))) =
     int (256::nat) *
       (v div int (256::nat) mod int ((2::nat)^(8*len))) +
     v mod int (256::nat)"
    by (rule mod_radix_split_low)
  have split:
    "v mod (256 * ?B) = 256 * (v div 256 mod ?B) + v mod 256"
    unfolding cast using split_raw by (simp only: of_nat_numeral)
  show ?case using result split radix_power_suc[of len]
    by (simp add: add.commute)
qed

lemma n_bytes_to_Z_range:
  assumes wf: "vector_wf n input_bytes"
  shows "0 \<le> n_bytes_to_Z n input_bytes \<and>
    n_bytes_to_Z n input_bytes < (2::int) ^ (8*n)"
  using wf
proof (induction n arbitrary: input_bytes)
  case 0
  then show ?case by (simp add: vector_wf_def)
next
  case (Suc n)
  then obtain b bs where shape: "input_bytes = b # bs"
    by (cases input_bytes; auto simp: vector_wf_def)
  from Suc.prems shape have tail_wf: "vector_wf n bs"
    by (simp add: vector_wf_def)
  from Suc.IH[OF tail_wf] have tail_lo: "0 \<le> n_bytes_to_Z n bs"
    and tail_hi: "n_bytes_to_Z n bs < (2::int) ^ (8*n)" by blast+
  have byte_lo: "0 \<le> b mod 256" and byte_hi: "b mod 256 \<le> 255" by simp_all
  have radix_suc: "(2::int) ^ (8 * Suc n) = 256 * (2 ^ (8*n))"
    by (simp add: power_add)
  have equation:
    "n_bytes_to_Z (Suc n) (b # bs) = b mod 256 + 256 * n_bytes_to_Z n bs"
    by simp
  show ?case unfolding shape equation
  proof
    show "0 \<le> b mod 256 + 256 * n_bytes_to_Z n bs"
      using byte_lo tail_lo by simp
  next
    have scaled: "256 * n_bytes_to_Z n bs \<le> 256 * ((2::int)^(8*n) - 1)"
      using tail_hi by simp
    show "b mod 256 + 256 * n_bytes_to_Z n bs < (2::int) ^ (8 * Suc n)"
    proof -
      have "b mod 256 + 256 * n_bytes_to_Z n bs
          \<le> 255 + 256 * ((2::int)^(8*n) - 1)"
        by (rule add_mono[OF byte_hi scaled])
      also have "... = 256 * (2 ^ (8*n)) - 1"
        by (simp add: algebra_simps)
      also have "... < 256 * (2 ^ (8*n))" by simp
      also have "... = 2 ^ (8 * Suc n)" using radix_suc by simp
      finally show ?thesis .
    qed
  qed
qed

lemma merge_n_bytes_self:
  assumes wf: "vector_wf n input_bytes"
  shows "merge_n_bytes n input_bytes (n_bytes_to_Z n input_bytes)"
  using n_bytes_to_Z_range[OF wf] wf
  by (auto simp: merge_n_bytes_def mod_pos_pos_trivial)

lemma merge_byte_equiv_merge_n_bytes:
  "Byte.eqm x y \<longleftrightarrow> merge_n_bytes 1 [x] y"
proof -
  have wf: "vector_wf 1 [x]" by (simp add: vector_wf_def)
  have encoded: "n_bytes_to_Z 1 [x] = x mod 256"
    using n_bytes_to_Z_wf[OF wf] by simp
  have modulus: "(2::int)^(8*(1::nat)) = 256" by simp
  show ?thesis unfolding Byte_eqm_mod Byte.modulus_def merge_n_bytes_def encoded
    apply (simp only: wf modulus)
    by (simp add: eq_commute)
qed

lemma merge_short_equiv_merge_n_bytes:
  "merge_short x1 x2 y \<longleftrightarrow> merge_n_bytes 2 [x1,x2] y"
proof -
  have wf: "vector_wf 2 [x1,x2]" by (simp add: vector_wf_def)
  have encoded:
    "n_bytes_to_Z 2 [x1,x2] = x1 mod 256 + (x2 mod 256) * (2^8)"
    using n_bytes_to_Z_wf[OF wf]
    by (simp add: encode_bytes.simps algebra_simps)
  show ?thesis unfolding merge_short_def merge_n_bytes_def
    using wf encoded by simp
qed

lemma merge_int_equiv_merge_n_bytes:
  "merge_int x1 x2 x3 x4 y \<longleftrightarrow>
   merge_n_bytes 4 [x1,x2,x3,x4] y"
proof -
  have wf: "vector_wf 4 [x1,x2,x3,x4]" by (simp add: vector_wf_def)
  have encoded:
    "n_bytes_to_Z 4 [x1,x2,x3,x4] =
      x1 mod 256 + (x2 mod 256) * (2^8) +
      (x3 mod 256) * (2^16) + (x4 mod 256) * (2^24)"
    using n_bytes_to_Z_wf[OF wf]
    by (simp add: encode_bytes.simps algebra_simps)
  show ?thesis unfolding merge_int_def merge_n_bytes_def
    using wf encoded by simp
qed

lemma merge_int64_equiv_merge_n_bytes:
  "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
   merge_n_bytes 8 [x1,x2,x3,x4,x5,x6,x7,x8] y"
proof -
  have wf: "vector_wf 8 [x1,x2,x3,x4,x5,x6,x7,x8]"
    by (simp add: vector_wf_def)
  have encoded: "n_bytes_to_Z 8 [x1,x2,x3,x4,x5,x6,x7,x8] = x1 mod 256 + (x2 mod 256) * (2^8) + (x3 mod 256) * (2^16) + (x4 mod 256) * (2^24) + (x5 mod 256) * (2^32) + (x6 mod 256) * (2^40) + (x7 mod 256) * (2^48) + (x8 mod 256) * (2^56)"
    apply (rule trans[OF n_bytes_to_Z_wf[OF wf]])
    apply (simp add: encode_bytes.simps algebra_simps)
    done
  show ?thesis
    unfolding merge_int64_def merge_n_bytes_def
    apply (subst encoded)
    using wf by simp
qed

lemma merge_short_eqm:
  assumes h1: "Byte.eqm x1 y1" and h2: "Byte.eqm x2 y2"
    and merged: "merge_short x1 x2 value"
  shows "merge_short y1 y2 value"
proof -
  from h1 have m1: "x1 mod 256 = y1 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h2 have m2: "x2 mod 256 = y2 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from merged have source:
    "value mod (2^16) = x1 mod 256 + (x2 mod 256) * (2^8)"
    unfolding merge_short_def .
  from source have target:
    "value mod (2^16) = y1 mod 256 + (y2 mod 256) * (2^8)"
    unfolding m1 m2 .
  show ?thesis unfolding merge_short_def using target .
qed

lemma merge_int_eqm:
  assumes h1: "Byte.eqm x1 y1" and h2: "Byte.eqm x2 y2"
    and h3: "Byte.eqm x3 y3" and h4: "Byte.eqm x4 y4"
    and merged: "merge_int x1 x2 x3 x4 value"
  shows "merge_int y1 y2 y3 y4 value"
proof -
  from h1 have m1: "x1 mod 256 = y1 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h2 have m2: "x2 mod 256 = y2 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h3 have m3: "x3 mod 256 = y3 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h4 have m4: "x4 mod 256 = y4 mod 256"
    by (simp add: Byte_eqm_mod Byte.modulus_def)
  from merged have source:
    "value mod (2^32) = x1 mod 256 + (x2 mod 256) * (2^8) +
      (x3 mod 256) * (2^16) + (x4 mod 256) * (2^24)"
    unfolding merge_int_def .
  from source have target:
    "value mod (2^32) = y1 mod 256 + (y2 mod 256) * (2^8) +
      (y3 mod 256) * (2^16) + (y4 mod 256) * (2^24)"
    unfolding m1 m2 m3 m4 .
  show ?thesis unfolding merge_int_def using target .
qed

lemma merge_int64_eqm:
  assumes h1: "Byte.eqm x1 y1" and h2: "Byte.eqm x2 y2"
    and h3: "Byte.eqm x3 y3" and h4: "Byte.eqm x4 y4"
    and h5: "Byte.eqm x5 y5" and h6: "Byte.eqm x6 y6"
    and h7: "Byte.eqm x7 y7" and h8: "Byte.eqm x8 y8"
    and merged: "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value"
  shows "merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 value"
proof -
  from h1 have m1: "x1 mod 256 = y1 mod 256" by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h2 have m2: "x2 mod 256 = y2 mod 256" by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h3 have m3: "x3 mod 256 = y3 mod 256" by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h4 have m4: "x4 mod 256 = y4 mod 256" by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h5 have m5: "x5 mod 256 = y5 mod 256" by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h6 have m6: "x6 mod 256 = y6 mod 256" by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h7 have m7: "x7 mod 256 = y7 mod 256" by (simp add: Byte_eqm_mod Byte.modulus_def)
  from h8 have m8: "x8 mod 256 = y8 mod 256" by (simp add: Byte_eqm_mod Byte.modulus_def)
  from merged have source:
    "value mod (2^64) =
      x1 mod 256 + (x2 mod 256) * (2^8) + (x3 mod 256) * (2^16) +
      (x4 mod 256) * (2^24) + (x5 mod 256) * (2^32) +
      (x6 mod 256) * (2^40) + (x7 mod 256) * (2^48) +
      (x8 mod 256) * (2^56)"
    unfolding merge_int64_def .
  from source have target:
    "value mod (2^64) =
      y1 mod 256 + (y2 mod 256) * (2^8) + (y3 mod 256) * (2^16) +
      (y4 mod 256) * (2^24) + (y5 mod 256) * (2^32) +
      (y6 mod 256) * (2^40) + (y7 mod 256) * (2^48) +
      (y8 mod 256) * (2^56)"
    unfolding m1 m2 m3 m4 m5 m6 m7 m8 .
  show ?thesis unfolding merge_int64_def using target .
qed

lemma merge_short_value_eqm:
  assumes mod_eq: "value mod (2^16) = value' mod (2^16)"
    and merged: "merge_short x1 x2 value"
  shows "merge_short x1 x2 value'"
proof -
  from merged have source:
    "value mod (2^16) = x1 mod 256 + (x2 mod 256) * (2^8)"
    unfolding merge_short_def .
  show ?thesis unfolding merge_short_def using trans[OF sym[OF mod_eq] source] .
qed

lemma merge_int_value_eqm:
  assumes mod_eq: "value mod (2^32) = value' mod (2^32)"
    and merged: "merge_int x1 x2 x3 x4 value"
  shows "merge_int x1 x2 x3 x4 value'"
proof -
  from merged have source:
    "value mod (2^32) = x1 mod 256 + (x2 mod 256) * (2^8) +
      (x3 mod 256) * (2^16) + (x4 mod 256) * (2^24)"
    unfolding merge_int_def .
  show ?thesis unfolding merge_int_def using trans[OF sym[OF mod_eq] source] .
qed

lemma merge_int64_value_eqm:
  assumes mod_eq: "value mod (2^64) = value' mod (2^64)"
    and merged: "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value"
  shows "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value'"
proof -
  from merged have source:
    "value mod (2^64) =
      x1 mod 256 + (x2 mod 256) * (2^8) + (x3 mod 256) * (2^16) +
      (x4 mod 256) * (2^24) + (x5 mod 256) * (2^32) +
      (x6 mod 256) * (2^40) + (x7 mod 256) * (2^48) +
      (x8 mod 256) * (2^56)"
    unfolding merge_int64_def .
  show ?thesis unfolding merge_int64_def using trans[OF sym[OF mod_eq] source] .
qed

sublocale endian: CEndianSig_Internal bytes_eqm n_bytes_to_Z Z_to_n_bytes
  merge_n_bytes merge_short merge_int merge_int64
proof unfold_locales
  show "\<And>n v1 v2. vector_wf n v1 \<Longrightarrow> vector_wf n v2 \<Longrightarrow>
      bytes_eqm n v1 v2 \<Longrightarrow> n_bytes_to_Z n v1 = n_bytes_to_Z n v2"
    by (blast intro: eqm_bytes_to_Z_eq)
  show "\<And>n v1 v2. bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v1"
    by (rule bytes_eqm_wf_left)
  show "\<And>n v1 v2. bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v2"
    by (rule bytes_eqm_wf_right)
  show "\<And>len value. n_bytes_to_Z len (Z_to_n_bytes value len) =
      value mod 2 ^ (8 * len)"
    by (rule Z_to_n_bytes_to_Z)
  show "\<And>len value. vector_wf len (Z_to_n_bytes value len)"
    by (rule Z_to_n_bytes_wf)
  show "\<And>n values. vector_wf n values \<Longrightarrow>
      merge_n_bytes n values (n_bytes_to_Z n values)"
    by (blast intro: merge_n_bytes_self)
  show "\<And>n values value. merge_n_bytes n values value \<Longrightarrow>
      vector_wf n values"
    by (simp add: merge_n_bytes_def vector_wf_def)
  show "\<And>x y. Byte.eqm x y \<longleftrightarrow> merge_n_bytes 1 [x] y"
    by (rule merge_byte_equiv_merge_n_bytes)
  show "\<And>x1 x2 y. merge_short x1 x2 y \<longleftrightarrow>
      merge_n_bytes 2 [x1, x2] y"
    by (rule merge_short_equiv_merge_n_bytes)
  show "\<And>x1 x2 x3 x4 y. merge_int x1 x2 x3 x4 y \<longleftrightarrow>
      merge_n_bytes 4 [x1, x2, x3, x4] y"
    by (rule merge_int_equiv_merge_n_bytes)
  show "\<And>x1 x2 x3 x4 x5 x6 x7 x8 y.
      merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
      merge_n_bytes 8 [x1, x2, x3, x4, x5, x6, x7, x8] y"
    by (rule merge_int64_equiv_merge_n_bytes)
  show "\<And>x1 y1 x2 y2 value. Byte.eqm x1 y1 \<Longrightarrow>
      Byte.eqm x2 y2 \<Longrightarrow> merge_short x1 x2 value \<Longrightarrow>
      merge_short y1 y2 value"
    by (blast intro: merge_short_eqm)
  show "\<And>x1 y1 x2 y2 x3 y3 x4 y4 value.
      Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
      Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
      merge_int x1 x2 x3 x4 value \<Longrightarrow> merge_int y1 y2 y3 y4 value"
    by (blast intro: merge_int_eqm)
  show "\<And>x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 value.
      Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
      Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
      Byte.eqm x5 y5 \<Longrightarrow> Byte.eqm x6 y6 \<Longrightarrow>
      Byte.eqm x7 y7 \<Longrightarrow> Byte.eqm x8 y8 \<Longrightarrow>
      merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
      merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 value"
    by (blast intro: merge_int64_eqm)
  show "\<And>value value' x1 x2. value mod 2 ^ 16 = value' mod 2 ^ 16 \<Longrightarrow>
      merge_short x1 x2 value \<Longrightarrow> merge_short x1 x2 value'"
    by (blast intro: merge_short_value_eqm)
  show "\<And>value value' x1 x2 x3 x4.
      value mod 2 ^ 32 = value' mod 2 ^ 32 \<Longrightarrow>
      merge_int x1 x2 x3 x4 value \<Longrightarrow> merge_int x1 x2 x3 x4 value'"
    by (blast intro: merge_int_value_eqm)
  show "\<And>value value' x1 x2 x3 x4 x5 x6 x7 x8.
      value mod 2 ^ 64 = value' mod 2 ^ 64 \<Longrightarrow>
      merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
      merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value'"
    by (blast intro: merge_int64_value_eqm)
qed

end

declare LittleEndian.bytes_eqm.simps[simp] LittleEndian.n_bytes_to_Z.simps[simp]
  LittleEndian.encode_bytes.simps[simp] LittleEndian.Z_to_n_bytes.simps[simp]
  LittleEndian.Z_to_n_bytes_wf[simp]

interpretation LittleEndian.endian: CEndianSig_Internal
  LittleEndian.bytes_eqm LittleEndian.n_bytes_to_Z LittleEndian.Z_to_n_bytes
  LittleEndian.merge_n_bytes LittleEndian.merge_short LittleEndian.merge_int LittleEndian.merge_int64
proof unfold_locales
  show "\<And>n v1 v2. vector_wf n v1 \<Longrightarrow> vector_wf n v2 \<Longrightarrow>
      LittleEndian.bytes_eqm n v1 v2 \<Longrightarrow> LittleEndian.n_bytes_to_Z n v1 = LittleEndian.n_bytes_to_Z n v2"
    by (blast intro: LittleEndian.eqm_bytes_to_Z_eq)
  show "\<And>n v1 v2. LittleEndian.bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v1"
    by (rule LittleEndian.bytes_eqm_wf_left)
  show "\<And>n v1 v2. LittleEndian.bytes_eqm n v1 v2 \<Longrightarrow> vector_wf n v2"
    by (rule LittleEndian.bytes_eqm_wf_right)
  show "\<And>len value. LittleEndian.n_bytes_to_Z len (LittleEndian.Z_to_n_bytes value len) =
      value mod 2 ^ (8 * len)"
    by (rule LittleEndian.Z_to_n_bytes_to_Z)
  show "\<And>len value. vector_wf len (LittleEndian.Z_to_n_bytes value len)"
    by (rule LittleEndian.Z_to_n_bytes_wf)
  show "\<And>n values. vector_wf n values \<Longrightarrow>
      LittleEndian.merge_n_bytes n values (LittleEndian.n_bytes_to_Z n values)"
    by (blast intro: LittleEndian.merge_n_bytes_self)
  show "\<And>n values value. LittleEndian.merge_n_bytes n values value \<Longrightarrow>
      vector_wf n values"
    by (simp add: LittleEndian.merge_n_bytes_def vector_wf_def)
  show "\<And>x y. Byte.eqm x y \<longleftrightarrow> LittleEndian.merge_n_bytes 1 [x] y"
    by (rule LittleEndian.merge_byte_equiv_merge_n_bytes)
  show "\<And>x1 x2 y. LittleEndian.merge_short x1 x2 y \<longleftrightarrow>
      LittleEndian.merge_n_bytes 2 [x1, x2] y"
    by (rule LittleEndian.merge_short_equiv_merge_n_bytes)
  show "\<And>x1 x2 x3 x4 y. LittleEndian.merge_int x1 x2 x3 x4 y \<longleftrightarrow>
      LittleEndian.merge_n_bytes 4 [x1, x2, x3, x4] y"
    by (rule LittleEndian.merge_int_equiv_merge_n_bytes)
  show "\<And>x1 x2 x3 x4 x5 x6 x7 x8 y.
      LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
      LittleEndian.merge_n_bytes 8 [x1, x2, x3, x4, x5, x6, x7, x8] y"
    by (rule LittleEndian.merge_int64_equiv_merge_n_bytes)
  show "\<And>x1 y1 x2 y2 value. Byte.eqm x1 y1 \<Longrightarrow>
      Byte.eqm x2 y2 \<Longrightarrow> LittleEndian.merge_short x1 x2 value \<Longrightarrow>
      LittleEndian.merge_short y1 y2 value"
    by (blast intro: LittleEndian.merge_short_eqm)
  show "\<And>x1 y1 x2 y2 x3 y3 x4 y4 value.
      Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
      Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
      LittleEndian.merge_int x1 x2 x3 x4 value \<Longrightarrow> LittleEndian.merge_int y1 y2 y3 y4 value"
    by (blast intro: LittleEndian.merge_int_eqm)
  show "\<And>x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 value.
      Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
      Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
      Byte.eqm x5 y5 \<Longrightarrow> Byte.eqm x6 y6 \<Longrightarrow>
      Byte.eqm x7 y7 \<Longrightarrow> Byte.eqm x8 y8 \<Longrightarrow>
      LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
      LittleEndian.merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 value"
    by (blast intro: LittleEndian.merge_int64_eqm)
  show "\<And>value value' x1 x2. value mod 2 ^ 16 = value' mod 2 ^ 16 \<Longrightarrow>
      LittleEndian.merge_short x1 x2 value \<Longrightarrow> LittleEndian.merge_short x1 x2 value'"
    by (blast intro: LittleEndian.merge_short_value_eqm)
  show "\<And>value value' x1 x2 x3 x4.
      value mod 2 ^ 32 = value' mod 2 ^ 32 \<Longrightarrow>
      LittleEndian.merge_int x1 x2 x3 x4 value \<Longrightarrow> LittleEndian.merge_int x1 x2 x3 x4 value'"
    by (blast intro: LittleEndian.merge_int_value_eqm)
  show "\<And>value value' x1 x2 x3 x4 x5 x6 x7 x8.
      value mod 2 ^ 64 = value' mod 2 ^ 64 \<Longrightarrow>
      LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value \<Longrightarrow>
      LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 value'"
    by (blast intro: LittleEndian.merge_int64_value_eqm)
qed

lemma BigEndian_bytes_eqm_source:
  "BigEndian.bytes_eqm n xs ys = byte_vector_eqm n xs ys"
  by (induction n xs ys rule: BigEndian.bytes_eqm.induct) simp_all

lemma LittleEndian_bytes_eqm_source:
  "LittleEndian.bytes_eqm n xs ys = byte_vector_eqm n xs ys"
  by (induction n xs ys rule: LittleEndian.bytes_eqm.induct) simp_all

interpretation BigEndian.source_endian: CEndianSig
  BigEndian.n_bytes_to_Z BigEndian.Z_to_n_bytes
  apply unfold_locales
  subgoal by (auto simp only: BigEndian_bytes_eqm_source[symmetric]
      intro: BigEndian.eqm_bytes_to_Z_eq)
  subgoal by (rule BigEndian.Z_to_n_bytes_to_Z)
  subgoal by simp
  subgoal by (rule BigEndian.Z_to_n_bytes_wf)
  done

interpretation LittleEndian.source_endian: CEndianSig
  LittleEndian.n_bytes_to_Z LittleEndian.Z_to_n_bytes
  apply unfold_locales
  subgoal by (auto simp only: LittleEndian_bytes_eqm_source[symmetric]
      intro: LittleEndian.eqm_bytes_to_Z_eq)
  subgoal by (rule LittleEndian.Z_to_n_bytes_to_Z)
  subgoal by simp
  subgoal by (rule LittleEndian.Z_to_n_bytes_wf)
  done

lemma byte_vector_eqm_normalize:
  assumes "vector_wf n xs"
  shows "byte_vector_eqm n xs (map (\<lambda>b. b mod 256) xs)"
  using assms
proof (induction n arbitrary: xs)
  case (0 xs)
  then show ?case by (simp add: vector_wf_def)
next
  case (Suc n xs)
  then obtain b bs where shape: "xs=b#bs" and wf: "vector_wf n bs"
    by (cases xs) (auto simp: vector_wf_def)
  show ?case using Suc.IH[OF wf]
    by (simp add: shape Byte_eqm_mod)
qed

context CEndianSig
begin

lemma n_bytes_to_Z_range:
  assumes wf: "vector_wf n xs"
  shows "0 \<le> n_bytes_to_Z n xs \<and> n_bytes_to_Z n xs < 2^(8*n)"
proof -
  let ?norm = "map (\<lambda>b::int. b mod 256)"
  let ?B = "{bs::int list. set bs \<subseteq> {0..<256} \<and> length bs=n}"
  let ?I = "{0..<2^(8*n)}::int set"
  let ?enc = "\<lambda>v. ?norm (Z_to_n_bytes v n)"
  have positive: "0 < (2::int)^(8*n)" by simp
  have finiteB: "finite ?B" by (rule finite_lists_length_eq) simp
  have cardB: "card ?B = 256^n"
    by (simp add: card_lists_length_eq)
  have cardI: "card ?I = 256^n"
    by (simp add: power_mult nat_power_eq)
  have normalize_in: "?norm bs \<in> ?B" if "vector_wf n bs" for bs
    using that unfolding vector_wf_def by auto
  have normalize_decode: "n_bytes_to_Z n (?norm bs) = n_bytes_to_Z n bs"
    if valid: "vector_wf n bs" for bs
  proof -
    have normalized: "vector_wf n (?norm bs)"
      using valid by (simp add: vector_wf_def)
    have "n_bytes_to_Z n bs = n_bytes_to_Z n (?norm bs)"
      by (rule eqm_bytes_to_Z_eq[OF valid normalized byte_vector_eqm_normalize[OF valid]])
    then show ?thesis by simp
  qed
  have encoded_in: "?enc v \<in> ?B" for v
    by (rule normalize_in[OF Z_to_n_bytes_wf])
  have roundtrip: "n_bytes_to_Z n (?enc v) = v" if member: "v \<in> ?I" for v
    using member normalize_decode[OF Z_to_n_bytes_wf, of v]
      Z_to_n_bytes_to_Z[of n v]
    by (simp add: mod_pos_pos_trivial)
  have injective: "inj_on ?enc ?I"
    by (rule inj_onI) (metis roundtrip)
  have subset: "?enc ` ?I \<subseteq> ?B" using encoded_in by blast
  have same_card: "card (?enc ` ?I) = card ?B"
    using card_image[OF injective] cardB cardI by simp
  have image: "?enc ` ?I = ?B"
    by (rule card_subset_eq[OF finiteB subset same_card])
  have "?norm xs \<in> ?B" by (rule normalize_in[OF wf])
  then have in_image: "?norm xs \<in> ?enc ` ?I" using image by simp
  then obtain v where member: "v \<in> ?I" and encoded: "?enc v = ?norm xs"
    by (auto elim: imageE)
  have "n_bytes_to_Z n xs = v"
    using roundtrip[OF member] encoded normalize_decode[OF wf] by simp
  with member show ?thesis by simp
qed

lemma source_byte_vector_wf:
  "byte_vector_eqm n xs ys \<Longrightarrow> vector_wf n xs \<and> vector_wf n ys"
  by (induction n xs ys rule: byte_vector_eqm.induct) (auto simp: vector_wf_def)

lemma source_merge_self:
  "vector_wf n bs \<Longrightarrow> merge_n_bytes n bs (n_bytes_to_Z n bs)"
  using n_bytes_to_Z_range
  by (simp add: merge_n_bytes_def mod_pos_pos_trivial)

lemma source_merge_wf:
  "merge_n_bytes n bs v \<Longrightarrow> vector_wf n bs"
  by (simp add: merge_n_bytes_def)

lemma source_merge_byte:
  "Byte.eqm x y \<longleftrightarrow> merge_n_bytes 1 [x] y"
  unfolding merge_n_bytes_def
  apply (subst n_bytes_to_Z_single)
  apply (simp add: vector_wf_def Byte_eqm_mod eq_commute)
  done

lemma source_merge_congr:
  assumes "byte_vector_eqm n xs ys" "merge_n_bytes n xs v"
  shows "merge_n_bytes n ys v"
  using assms source_byte_vector_wf[OF assms(1)] eqm_bytes_to_Z_eq
  unfolding merge_n_bytes_def by metis

lemma source_short_congr:
  assumes "Byte.eqm x1 y1" "Byte.eqm x2 y2" "merge_short x1 x2 v"
  shows "merge_short y1 y2 v"
proof -
  have "byte_vector_eqm 2 [x1,x2] [y1,y2]"
    using assms by (simp add: numeral_eq_Suc)
  then show ?thesis using assms(3) source_merge_congr
    unfolding merge_short_def by blast
qed

lemma source_int_congr:
  assumes "Byte.eqm x1 y1" "Byte.eqm x2 y2" "Byte.eqm x3 y3" "Byte.eqm x4 y4"
    "merge_int x1 x2 x3 x4 v"
  shows "merge_int y1 y2 y3 y4 v"
proof -
  have "byte_vector_eqm 4 [x1,x2,x3,x4] [y1,y2,y3,y4]"
    using assms by (simp add: numeral_eq_Suc)
  then show ?thesis using assms(5) source_merge_congr
    unfolding merge_int_def by blast
qed

lemma source_int64_congr:
  assumes "Byte.eqm x1 y1" "Byte.eqm x2 y2" "Byte.eqm x3 y3" "Byte.eqm x4 y4"
    "Byte.eqm x5 y5" "Byte.eqm x6 y6" "Byte.eqm x7 y7" "Byte.eqm x8 y8"
    "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v"
  shows "merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 v"
proof -
  have "byte_vector_eqm 8 [x1,x2,x3,x4,x5,x6,x7,x8] [y1,y2,y3,y4,y5,y6,y7,y8]"
    using assms by (simp add: numeral_eq_Suc)
  then show ?thesis using assms(9) source_merge_congr
    unfolding merge_int64_def by blast
qed

lemma source_short_value:
  "v mod (2^16) = w mod (2^16) \<Longrightarrow>
    merge_short a b v \<Longrightarrow> merge_short a b w"
  by (simp add: merge_short_def merge_n_bytes_def)

lemma source_int_value:
  "v mod (2^32) = w mod (2^32) \<Longrightarrow>
    merge_int a b c d v \<Longrightarrow> merge_int a b c d w"
  by (simp add: merge_int_def merge_n_bytes_def)

lemma source_int64_value:
  "v mod (2^64) = w mod (2^64) \<Longrightarrow>
    merge_int64 a b c d e f g h v \<Longrightarrow> merge_int64 a b c d e f g h w"
  by (simp add: merge_int64_def merge_n_bytes_def)

lemma source_internal_endian:
  "CEndianSig_Internal byte_vector_eqm n_bytes_to_Z Z_to_n_bytes
    merge_n_bytes merge_short merge_int merge_int64"
  by unfold_locales
    (fact eqm_bytes_to_Z_eq source_byte_vector_wf[THEN conjunct1]
      source_byte_vector_wf[THEN conjunct2] Z_to_n_bytes_to_Z Z_to_n_bytes_wf
      source_merge_self source_merge_wf source_merge_byte
      merge_short_def merge_int_def merge_int64_def
      source_short_congr source_int_congr source_int64_congr
      source_short_value source_int_value source_int64_value)+


sublocale retained?: CEndianSig_Internal byte_vector_eqm n_bytes_to_Z Z_to_n_bytes
  merge_n_bytes merge_short merge_int merge_int64
  by (rule source_internal_endian)

end

lemma canonical_endian_iff:
  "CEndianSig decode encode \<longleftrightarrow>
    CEndianSig_Internal byte_vector_eqm decode encode
      (CEndian_Operations.merge_n_bytes decode)
      (CEndian_Operations.merge_short decode)
      (CEndian_Operations.merge_int decode)
      (CEndian_Operations.merge_int64 decode)"
proof
  assume source: "CEndianSig decode encode"
  interpret E: CEndianSig decode encode by (rule source)
  show "CEndianSig_Internal byte_vector_eqm decode encode
      (CEndian_Operations.merge_n_bytes decode)
      (CEndian_Operations.merge_short decode)
      (CEndian_Operations.merge_int decode)
      (CEndian_Operations.merge_int64 decode)"
    by (rule E.source_internal_endian)
next
  assume legacy: "CEndianSig_Internal byte_vector_eqm decode encode
      (CEndian_Operations.merge_n_bytes decode)
      (CEndian_Operations.merge_short decode)
      (CEndian_Operations.merge_int decode)
      (CEndian_Operations.merge_int64 decode)"
  interpret E: CEndianSig_Internal byte_vector_eqm decode encode
      "CEndian_Operations.merge_n_bytes decode"
      "CEndian_Operations.merge_short decode"
      "CEndian_Operations.merge_int decode"
      "CEndian_Operations.merge_int64 decode" by (rule legacy)
  have single: "decode 1 [x] = x mod 256" for x
    using E.merge_byte_equiv_merge_n_bytes[of x x]
    by (simp add: CEndian_Operations.merge_n_bytes_def Byte.eqm_def vector_wf_def)
  show "CEndianSig decode encode"
    by unfold_locales
      (fact E.eqm_bytes_to_Z_eq E.Z_to_n_bytes_to_Z single E.Z_to_n_bytes_wf)+
qed

end
