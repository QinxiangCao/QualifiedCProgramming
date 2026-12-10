theory P001_1031A_golden_plate_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition Pre :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Pre w h k = True"

definition RingCell :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "RingCell w h k row col =
    (0 \<le> row \<and> row < w \<and> 0 \<le> col \<and> col < h \<and>
      (\<exists>i. 0 \<le> i \<and> i < k \<and>
        (((row = 2*i \<or> row = w-1-2*i) \<and> 2*i \<le> col \<and> col < h-2*i) \<or>
         ((col = 2*i \<or> col = h-1-2*i) \<and> 2*i \<le> row \<and> row < w-2*i))))"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec w h k out =
    (out = Finite_Operations.set_card
      (finite_Z_range' 0 (w*h) (\<lambda>z. RingCell w h k (z div h) (z mod h)))
      (\<lambda>z. 0 \<le> z \<and> z < w*h \<and> RingCell w h k (z div h) (z mod h)))"

lemma numbered_cells_finite:
  "Finite (\<lambda>z. 0 \<le> z \<and> z < w*h \<and> RingCell w h k (z div h) (z mod h))
    (finite_Z_range' 0 (w*h) (\<lambda>z. RingCell w h k (z div h) (z mod h)))"
  by (rule finite_Z_range'_valid)

lemma Spec_card:
  "Spec w h k out \<longleftrightarrow>
    out = int (card {z. 0 \<le> z \<and> z < w*h \<and> RingCell w h k (z div h) (z mod h)})"
  unfolding Spec_def Finite_Operations.set_card_def
  using Finite.set_sum_equation[OF numbered_cells_finite, where f="\<lambda>_. 1"]
  by simp

end
