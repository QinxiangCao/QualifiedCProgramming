theory Source_Annotation_Test_Lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

type_synonym carrier = int
type_synonym 'a box = "'a list"
type_synonym record_data = "int \<times> int"

definition carrier_value :: "carrier \<Rightarrow> int" where
  "carrier_value x = x"

definition box_contents :: "'a box \<Rightarrow> 'a list" where
  "box_contents xs = xs"

definition left_field :: "record_data \<Rightarrow> int" where
  "left_field r = fst r"

definition right_field :: "record_data \<Rightarrow> int" where
  "right_field r = snd r"

bundle annotation_pair
begin
notation left_field ("test'_left")
end

end
