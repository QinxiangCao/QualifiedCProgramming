theory P010_48A_rock_paper_scissors_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition rock :: "int list" where
  "rock = [114, 111, 99, 107]"

definition paper :: "int list" where
  "paper = [112, 97, 112, 101, 114]"

definition scissors :: "int list" where
  "scissors = [115, 99, 105, 115, 115, 111, 114, 115]"

definition Gesture :: "int list \<Rightarrow> bool" where
  "Gesture g \<longleftrightarrow> g = rock \<or> g = paper \<or> g = scissors"

definition Beats :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Beats x y \<longleftrightarrow>
    (x = rock \<and> y = scissors) \<or>
    (x = scissors \<and> y = paper) \<or>
    (x = paper \<and> y = rock)"

definition Pre :: "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Pre f m s \<longleftrightarrow> Gesture f \<and> Gesture m \<and> Gesture s"

definition Spec :: "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Spec f m s out \<longleftrightarrow>
    (out = [70] \<and> Beats f m \<and> Beats f s) \<or>
    (out = [77] \<and> Beats m f \<and> Beats m s) \<or>
    (out = [83] \<and> Beats s f \<and> Beats s m) \<or>
    (out = [63] \<and>
      \<not> (Beats f m \<and> Beats f s) \<and>
      \<not> (Beats m f \<and> Beats m s) \<and>
      \<not> (Beats s f \<and> Beats s m))"

end
