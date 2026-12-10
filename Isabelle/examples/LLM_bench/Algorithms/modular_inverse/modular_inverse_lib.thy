theory modular_inverse_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition ModularInverse :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ModularInverse a modulus inverse_value \<longleftrightarrow>
    (\<exists>coefficient. a * inverse_value + modulus * coefficient = 1)"

end
