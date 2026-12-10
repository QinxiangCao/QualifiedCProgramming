theory strcat_proof_lib imports strcat_goal begin

lemma missing_last__strcat:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  shows "CommonAssertion.SimpleC_Store_Operations.store_array_missing_i_rec join is_unit
     storeF x (lo + int (length xs)) lo (lo + int (length xs) + 1) (xs @ [a]) =
   CommonAssertion.SimpleC_Store_Operations.store_array_rec join is_unit
     storeF x lo (lo + int (length xs)) xs"
proof (induction xs arbitrary: lo)
  case Nil
  show ?case
    by (simp add: CommonAssertion.SimpleC_Store_Operations.store_array_missing_i_rec.simps
        CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
        DerivedNamesSig.andp_def DerivedNamesSig.orp_def
        DerivedNamesSig.coq_prop_def)
next
  case (Cons b xs)
  have index: "lo + int (length (b # xs)) = (lo + 1) + int (length xs)" by simp
  show ?case using Cons.IH[where lo="lo + 1"]
    by (simp add: CommonAssertion.SimpleC_Store_Operations.store_array_missing_i_rec.simps
        CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
        DerivedNamesSig.andp_def DerivedNamesSig.orp_def
        DerivedNamesSig.coq_prop_def algebra_simps)
qed

lemma missing_last_zero__strcat:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  shows "CommonAssertion.SimpleC_Store_Operations.store_array_missing_i_rec join is_unit
     storeF x (int (length xs)) 0 (int (length xs) + 1) (xs @ [a]) =
   CommonAssertion.SimpleC_Store_Operations.store_array_rec join is_unit
     storeF x 0 (int (length xs)) xs"
  using missing_last__strcat[where lo=0 and storeF=storeF and x=x and xs=xs and a=a
      and join=join and is_unit=is_unit] by simp

lemma missing_last__strncat:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  shows "CommonAssertion.SimpleC_Store_Operations.store_array_missing_i_rec join is_unit
     storeF x (lo + int (length xs)) lo (lo + int (length xs) + 1) (xs @ [a]) =
   CommonAssertion.SimpleC_Store_Operations.store_array_rec join is_unit
     storeF x lo (lo + int (length xs)) xs"
proof (induction xs arbitrary: lo)
  case Nil
  show ?case
    by (simp add: CommonAssertion.SimpleC_Store_Operations.store_array_missing_i_rec.simps
        CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
        DerivedNamesSig.andp_def DerivedNamesSig.orp_def
        DerivedNamesSig.coq_prop_def)
next
  case (Cons b xs)
  have index: "lo + int (length (b # xs)) = (lo + 1) + int (length xs)" by simp
  show ?case using Cons.IH[where lo="lo + 1"]
    by (simp add: CommonAssertion.SimpleC_Store_Operations.store_array_missing_i_rec.simps
        CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
        DerivedNamesSig.andp_def DerivedNamesSig.orp_def
        DerivedNamesSig.coq_prop_def algebra_simps)
qed

lemma missing_last_zero__strncat:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
  shows "CommonAssertion.SimpleC_Store_Operations.store_array_missing_i_rec join is_unit
     storeF x (int (length xs)) 0 (int (length xs) + 1) (xs @ [a]) =
   CommonAssertion.SimpleC_Store_Operations.store_array_rec join is_unit
     storeF x 0 (int (length xs)) xs"
  using missing_last__strncat[where lo=0 and storeF=storeF and x=x and xs=xs and a=a
      and join=join and is_unit=is_unit] by simp
end
