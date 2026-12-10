theory Endian_Derived_Test
  imports SimpleC_SL.SimpleCSeparationLogic
begin

context CRules32
begin

lemma concrete_32_store_uses_big_endian_merge:
  "merge_short a b v = BigEndian.merge_short a b v"
  by (simp add: DerivedPred_Operations_Internal.merge_short_def)

end

context Snaive_C_Rules32
begin

lemma snaive_32_uses_source_big_endian:
  "merge_short a b v = BigEndian.merge_short a b v"
  by (simp add: DerivedPred_Operations_Internal.merge_short_def)

end

context CRules64
begin

lemma concrete_64_store_uses_big_endian_merge:
  "merge_int64 a b c d e f g h v = BigEndian.merge_int64 a b c d e f g h v"
  by (simp add: DerivedPred_Operations_Internal.merge_int64_def)

end

context Snaive_C_Rules64
begin

lemma snaive_64_uses_source_big_endian:
  "merge_int64 a b c d e f g h v = BigEndian.merge_int64 a b c d e f g h v"
  by (simp add: DerivedPred_Operations_Internal.merge_int64_def)

end


end
