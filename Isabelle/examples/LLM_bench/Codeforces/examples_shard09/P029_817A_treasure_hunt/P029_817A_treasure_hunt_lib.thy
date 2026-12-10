theory P029_817A_treasure_hunt_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition Pre :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Pre x1 y1 x2 y2 x y \<longleftrightarrow> True"

definition AbsDiff :: "int \<Rightarrow> int \<Rightarrow> int" where
  "AbsDiff a b = (if a < b then b - a else a - b)"

definition Reachable :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Reachable x1 y1 x2 y2 x y \<longleftrightarrow>
    Coqlib.zrem (AbsDiff x1 x2) x = 0 \<and>
    Coqlib.zrem (AbsDiff y1 y2) y = 0 \<and>
    Coqlib.zrem (Coqlib.zquot (AbsDiff x1 x2) x) 2 =
    Coqlib.zrem (Coqlib.zquot (AbsDiff y1 y2) y) 2"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec x1 y1 x2 y2 x y out \<longleftrightarrow>
    ((Reachable x1 y1 x2 y2 x y \<and> out = 1) \<or>
     (\<not> Reachable x1 y1 x2 y2 x y \<and> out = 0))"

end
