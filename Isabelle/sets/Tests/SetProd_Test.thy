theory SetProd_Test
  imports SetsClass.SetProd
begin

lemma product_keeps_left_and_right_arguments:
  "prod (\<and>) (\<lambda>x::nat. x = 1) (\<lambda>y::nat. y = 2) 1 2"
  by (simp add: prod_def)

lemma product_rejects_swapped_value:
  "\<not> prod (\<and>) (\<lambda>x::nat. x = 1) (\<lambda>y::nat. y = 2) 2 1"
  by (simp add: prod_def)

end
