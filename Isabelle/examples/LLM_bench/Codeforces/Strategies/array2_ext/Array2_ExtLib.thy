theory Array2_ExtLib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "ListLib.Length"
begin

text \<open>对应 Rocq/examples/LLM_bench/Codeforces/array2_ext_lib.v。
部分初始化的值投影与已定义性保持独立；None 的值投影为源指定的整数0。\<close>

locale Array2
begin

definition some_rows :: "int list list \<Rightarrow> int option list list" where
  "some_rows rows = map (map Some) rows"

definition mixed_cell :: "int option list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
  where mixed_cell_definition:
  "mixed_cell row j v \<longleftrightarrow> Znth j row None = Some v"

definition mixed_val :: "int option list \<Rightarrow> int \<Rightarrow> int" where
  "mixed_val row j = (case Znth j row None of Some v \<Rightarrow> v | None \<Rightarrow> 0)"

definition mixed_def :: "int option list \<Rightarrow> int \<Rightarrow> bool" where
  "mixed_def row j \<longleftrightarrow> (\<exists>v. Znth j row None = Some v)"

lemma mixed_def_val:
  "mixed_def row j \<Longrightarrow> Znth j row None = Some (mixed_val row j)"
  by (auto simp: mixed_def_def mixed_val_def)

lemma mixed_cell_def: "mixed_cell row j v \<Longrightarrow> mixed_def row j"
  by (auto simp: mixed_cell_definition mixed_def_def)

lemma mixed_cell_val: "mixed_cell row j v \<Longrightarrow> mixed_val row j = v"
  by (simp add: mixed_cell_definition mixed_val_def)

definition replace_mixed_row :: "int \<Rightarrow> int option list \<Rightarrow> int option list list \<Rightarrow> int option list list" where
  "replace_mixed_row i row rows = replace_Znth i row rows"

definition replace_row :: "int \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list list" where
  "replace_row i row rows = replace_Znth i row rows"

lemma replace_row_Znth:
  "replace_row i (Znth i rows d) rows = rows"
  unfolding replace_row_def by (rule replace_Znth_Znth)

lemma replace_mixed_row_Znth:
  "replace_mixed_row i (Znth i rows d) rows = rows"
  unfolding replace_mixed_row_def by (rule replace_Znth_Znth)

lemma replace_row_roundtrip:
  "replace_row i (replace_Znth j (Znth j (Znth i rows d) d') (Znth i rows d)) rows = rows"
  by (simp add: replace_Znth_Znth replace_row_Znth)

lemma replace_mixed_row_roundtrip:
  "replace_mixed_row i (replace_Znth j (Znth j (Znth i rows d) d') (Znth i rows d)) rows = rows"
  by (simp add: replace_Znth_Znth replace_mixed_row_Znth)

end

locale Array2Convert = QCP32BE_Operations
begin

definition undef_rows :: "int \<Rightarrow> int \<Rightarrow> int option list list" where
  "undef_rows n m = replicate (nat n) (replicate (nat m) None)"

interpretation rules?: QCP32BE_Rules by unfold_locales
unbundle qcp_sac

lemma int_undef_rec_to_mixed_rec:
  "store_undef_array_rec (IntArray2.undef_row_store m) x lo hi k |--
    store_array_rec (IntArray2.mixed_row_store m) x lo hi (replicate k (replicate (nat m) None))"
proof (induction k arbitrary: lo)
  case 0
  show ?case by (simp add: store_undef_array_rec.simps store_array_rec.simps
    DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
next
  case (Suc k)
  have head: "IntArray2.undef_row_store m x lo |--
      IntArray2.mixed_row_store m x lo (replicate (nat m) None)"
    unfolding IntArray2.undef_row_store_def IntArray2.mixed_row_store_def
    by (rule IntArray.undef_full_to_mixed_full)
  have tail: "store_undef_array_rec (IntArray2.undef_row_store m) x (lo+1) hi k |--
      store_array_rec (IntArray2.mixed_row_store m) x (lo+1) hi (replicate k (replicate (nat m) None))"
    by (rule Suc.IH)
  show ?case using head tail
    unfolding store_undef_array_rec.simps store_array_rec.simps replicate.simps
      DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
qed

lemma int_undef_full_to_mixed_full:
  "IntArray2.undef_full x n m |-- IntArray2.mixed_full x n m (Array2Convert.undef_rows n m)"
  unfolding IntArray2.undef_full_def IntArray2.mixed_full_def Array2Convert.undef_rows_def
    store_undef_array_def store_array_def
  by (rule int_undef_rec_to_mixed_rec)

lemma int_mixed_rec_to_rec:
  fixes rows :: "int list list"
  shows "store_array_rec (IntArray2.mixed_row_store m) x lo hi (map (map Some) rows) |--
    store_array_rec (IntArray2.row_store m) x lo hi rows"
proof (induction rows arbitrary: lo)
  case Nil show ?case by (simp add: DerivedNamesSig.derivable1_def)
next
  case (Cons row rows)
  have head: "IntArray2.mixed_row_store m x lo (map Some row) |-- IntArray2.row_store m x lo row"
    unfolding IntArray2.mixed_row_store_def IntArray2.row_store_def
    by (rule IntArray.mixed_full_to_full)
  show ?case using head Cons.IH[of "lo+1"]
    unfolding list.map store_array_rec.simps
      DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
qed

lemma int_mixed_full_to_full:
  "IntArray2.mixed_full x n m (Array2.some_rows rows) |-- IntArray2.full x n m rows"
  unfolding IntArray2.mixed_full_def IntArray2.full_def Array2.some_rows_def store_array_def
  by (rule int_mixed_rec_to_rec)

lemma char_mixed_rec_to_rec:
  fixes rows :: "int list list"
  shows "store_array_rec (CharArray2.mixed_row_store m) x lo hi (map (map Some) rows) |--
    store_array_rec (CharArray2.row_store m) x lo hi rows"
proof (induction rows arbitrary: lo)
  case Nil show ?case by (simp add: DerivedNamesSig.derivable1_def)
next
  case (Cons row rows)
  have head: "CharArray2.mixed_row_store m x lo (map Some row) |-- CharArray2.row_store m x lo row"
    unfolding CharArray2.mixed_row_store_def CharArray2.row_store_def
    by (rule CharArray.mixed_full_to_full)
  show ?case using head Cons.IH[of "lo+1"]
    unfolding list.map store_array_rec.simps
      DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
qed

lemma char_mixed_full_to_full:
  "CharArray2.mixed_full x n m (Array2.some_rows rows) |-- CharArray2.full x n m rows"
  unfolding CharArray2.mixed_full_def CharArray2.full_def Array2.some_rows_def store_array_def
  by (rule char_mixed_rec_to_rec)

lemma char_undef_rec_to_mixed_rec:
  "store_undef_array_rec (CharArray2.undef_row_store m) x lo hi k |--
    store_array_rec (CharArray2.mixed_row_store m) x lo hi (replicate k (replicate (nat m) None))"
proof (induction k arbitrary: lo)
  case 0
  show ?case by (simp add: store_undef_array_rec.simps store_array_rec.simps
    DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
next
  case (Suc k)
  have head: "CharArray2.undef_row_store m x lo |--
      CharArray2.mixed_row_store m x lo (replicate (nat m) None)"
    unfolding CharArray2.undef_row_store_def CharArray2.mixed_row_store_def
    by (rule CharArray.undef_full_to_mixed_full)
  have tail: "store_undef_array_rec (CharArray2.undef_row_store m) x (lo+1) hi k |--
      store_array_rec (CharArray2.mixed_row_store m) x (lo+1) hi (replicate k (replicate (nat m) None))"
    by (rule Suc.IH)
  show ?case using head tail
    unfolding store_undef_array_rec.simps store_array_rec.simps replicate.simps
      DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
qed

lemma char_undef_full_to_mixed_full:
  "CharArray2.undef_full x n m |-- CharArray2.mixed_full x n m (Array2Convert.undef_rows n m)"
  unfolding CharArray2.undef_full_def CharArray2.mixed_full_def Array2Convert.undef_rows_def
    store_undef_array_def store_array_def
  by (rule char_undef_rec_to_mixed_rec)

end

end
