theory P022_245B_internet_address_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition LowercaseNonempty :: "int list \<Rightarrow> bool" where
  "LowercaseNonempty s \<longleftrightarrow> 0 < Zlength s \<and> list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) s"

definition RestoredInternetAddress :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "RestoredInternetAddress plain address \<longleftrightarrow>
    (\<exists>protocol domain context.
      (protocol = [104,116,116,112] \<or> protocol = [102,116,112]) \<and>
      LowercaseNonempty domain \<and>
      (context = [] \<or> LowercaseNonempty context) \<and>
      plain = protocol @ domain @ [114,117] @ context \<and>
      address = protocol @ [58,47,47] @ domain @ [46,114,117] @
        (case context of [] \<Rightarrow> [] | _ \<Rightarrow> [47] @ context))"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre plain \<longleftrightarrow> 1 \<le> Zlength plain \<and> Zlength plain \<le> 50 \<and>
    list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) plain \<and>
    (\<exists>address. RestoredInternetAddress plain address)"

definition Spec :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Spec plain address \<longleftrightarrow> RestoredInternetAddress plain address"

lemma Forall_firstn__final_semantic:
  fixes P :: "'a \<Rightarrow> bool" and n :: nat and l :: "'a list"
  assumes "list_all P l"
  shows "list_all P (take n l)"
  using assms by (auto simp: list_all_iff dest: in_set_takeD)

lemma Forall_skipn__final_semantic:
  fixes P :: "'a \<Rightarrow> bool" and n :: nat and l :: "'a list"
  assumes "list_all P l"
  shows "list_all P (drop n l)"
  using assms by (auto simp: list_all_iff dest: in_set_dropD)

lemma restored_address_with_context__final_semantic:
  fixes plain protocol domain "context" :: "int list"
  assumes "protocol = [104,116,116,112] \<or> protocol = [102,116,112]"
    "LowercaseNonempty domain"
    "LowercaseNonempty context"
    "plain = protocol @ domain @ [114,117] @ context"
  shows "RestoredInternetAddress plain
    (protocol @ [58,47,47] @ domain @ [46,114,117] @ [47] @ context)"
proof -
  have nonempty: "context \<noteq> []" using assms(3)
    by (auto simp: LowercaseNonempty_def)
  show ?thesis
    unfolding RestoredInternetAddress_def
    apply (rule exI[where x=protocol])
    apply (rule exI[where x=domain])
    apply (rule exI[where x="context"])
    using assms nonempty by (cases "context") auto
qed

lemma restored_address_without_context__final_semantic:
  fixes plain protocol domain :: "int list"
  assumes "protocol = [104,116,116,112] \<or> protocol = [102,116,112]"
    "LowercaseNonempty domain"
    "plain = protocol @ domain @ [114,117]"
  shows "RestoredInternetAddress plain
    (protocol @ [58,47,47] @ domain @ [46,114,117])"
  unfolding RestoredInternetAddress_def
  apply (rule exI[where x=protocol])
  apply (rule exI[where x=domain])
  apply (rule exI[where x="[]"])
  using assms by simp

end
