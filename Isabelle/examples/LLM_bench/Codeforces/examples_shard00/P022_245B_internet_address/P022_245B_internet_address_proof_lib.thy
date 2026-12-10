theory P022_245B_internet_address_proof_lib imports P022_245B_internet_address_goal begin

lemma protocol_marker__input_scan:
  fixes plain :: "int list" and p :: int
  assumes pre: "Pre plain"
    and plen: "p = (if Znth 0 (Stdlib_StringLib.c_string plain) 0 = 104 then 4 else 3)"
  shows "\<exists>marker. sublist 0 p plain =
      (if p = 4 then [104,116,116,112] else [102,116,112]) \<and>
    p + 1 \<le> marker \<and> marker + 1 < Zlength plain \<and>
    Znth marker plain 0 = 114 \<and> Znth (marker+1) plain 0 = 117"
proof -
  obtain protocol domain ctxt where decomp:
    "protocol = [104,116,116,112] \<or> protocol = [102,116,112]"
    "LowercaseNonempty domain"
    "plain = protocol @ domain @ [114,117] @ ctxt"
    using pre unfolding Pre_def RestoredInternetAddress_def by blast
  have dom: "1 \<le> int (length domain)"
    using decomp(2) unfolding LowercaseNonempty_def by (cases domain) auto
  from decomp(1) show ?thesis
  proof
    assume proto: "protocol = [104,116,116,112]"
    have pp: "p = 4" using plen decomp(3) proto
      by (simp add: Stdlib_StringLib.c_string_def Znth_def)
    show ?thesis
      apply (rule exI[where x="4 + int (length domain)"])
      using dom decomp(3) proto pp
      by (simp add: sublist_def Znth_def nat_add_distrib nth_append)
  next
    assume proto: "protocol = [102,116,112]"
    have pp: "p = 3" using plen decomp(3) proto
      by (simp add: Stdlib_StringLib.c_string_def Znth_def)
    show ?thesis
      apply (rule exI[where x="3 + int (length domain)"])
      using dom decomp(3) proto pp
      by (simp add: sublist_def Znth_def nat_add_distrib nth_append)
  qed
qed

lemma sublist_snoc__output_copy:
  fixes xs :: "int list"
  assumes "0 \<le> l" "l \<le> i" "i < Zlength xs"
  shows "sublist l i xs @ [Znth i (xs@[0]) 0] = sublist l (i+1) xs"
proof -
  have iz: "0 \<le> i" using assms by linarith
  have split: "sublist l (i+1) xs = sublist l i xs @ sublist i (i+1) xs"
    by (rule sublist_split) (use assms in \<open>linarith+\<close>)
  have nb: "nat i < length xs" using iz assms(3) by simp
  have nth: "Znth i (xs@[0]) 0 = Znth i xs 0"
    using nb by (simp add: Znth_def nth_append)
  show ?thesis using split sublist_single[OF iz assms(3), where d=0] nth by simp
qed

lemma sublist_snoc__context_copy:
  fixes xs :: "int list" and l i :: int
  assumes "0 \<le> l" "l \<le> i" "i < Zlength xs"
  shows "Positional.sublist l i xs @ [Znth i (xs @ [0]) 0] = Positional.sublist l (i+1) xs"
proof -
  have zi: "0 \<le> i" using assms by linarith
  have bound: "nat i < length xs" using assms zi by simp
  have step: "nat (i+1) = Suc (nat i)" using zi by simp
  have lo: "nat l \<le> nat i" using assms by simp
  show ?thesis
    using bound lo
    by (simp add: Positional.sublist_def Positional.Znth_def step
        take_Suc_conv_app_nth drop_append nth_append)
qed

lemma address_decomposition__address_semantics:
  fixes xs :: "int list" and p r :: int
  assumes pre: "Pre xs" and p: "0 \<le> p" and pr: "p + 1 \<le> r"
    and rn: "r + 1 < Zlength xs"
    and a: "Znth r xs 0 = 114" and b: "Znth (r+1) xs 0 = 117"
  shows "LowercaseNonempty (Positional.sublist p r xs) \<and>
    (Positional.sublist (r+2) (Zlength xs) xs = [] \<or>
     LowercaseNonempty (Positional.sublist (r+2) (Zlength xs) xs)) \<and>
    xs = Positional.sublist 0 p xs @ Positional.sublist p r xs @ [114,117] @
      Positional.sublist (r+2) (Zlength xs) xs"
proof -
  have bounds: "0 \<le> r" "p \<le> r" "r+2 \<le> Zlength xs" "0 \<le> r+2"
    using p pr rn by linarith+
  have all: "list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) xs"
    using pre by (simp add: Pre_def)
  have suball: "\<And>lo hi. list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) (Positional.sublist lo hi xs)"
    unfolding Positional.sublist_def
    by (rule Forall_skipn__final_semantic, rule Forall_firstn__final_semantic, rule all)
  have len: "Zlength (Positional.sublist p r xs) = r-p"
    by (rule Length.Zlength_sublist) (use p pr rn in linarith)+
  have dom: "LowercaseNonempty (Positional.sublist p r xs)"
    using suball[of p r] len pr by (simp add: LowercaseNonempty_def; linarith)
  have ctx: "Positional.sublist (r+2) (Zlength xs) xs = [] \<or>
      LowercaseNonempty (Positional.sublist (r+2) (Zlength xs) xs)"
    using suball[of "r+2" "Zlength xs"]
    by (auto simp: LowercaseNonempty_def Positional.Zlength_def)
  have split0: "xs = Positional.sublist 0 p xs @ Positional.sublist p (Zlength xs) xs"
  proof -
    have "Positional.sublist 0 (Zlength xs) xs = Positional.sublist 0 p xs @ Positional.sublist p (Zlength xs) xs"
      by (rule Length.sublist_split) (use p pr rn in linarith)+
    then show ?thesis by (simp add: Positional.sublist_def)
  qed
  have split1: "Positional.sublist p (Zlength xs) xs = Positional.sublist p r xs @ Positional.sublist r (Zlength xs) xs"
    by (rule Length.sublist_split) (use p pr rn in linarith)+
  have split2: "Positional.sublist r (Zlength xs) xs = Positional.sublist r (r+1) xs @ Positional.sublist (r+1) (Zlength xs) xs"
    by (rule Length.sublist_split) (use bounds rn in linarith)+
  have split3: "Positional.sublist (r+1) (Zlength xs) xs = Positional.sublist (r+1) (r+2) xs @ Positional.sublist (r+2) (Zlength xs) xs"
    by (rule Length.sublist_split) (use bounds rn in linarith)+
  have one: "Positional.sublist r (r+1) xs = [114]"
    using Length.sublist_single[of r xs 0] bounds rn a by simp
  have two: "Positional.sublist (r+1) (r+2) xs = [117]"
    using Length.sublist_single[of "r+1" xs 0] bounds rn b by (simp add: algebra_simps)
  show ?thesis using dom ctx split0 split1 split2 split3 one two by simp
qed

lemma address_spec_context__address_semantics:
  fixes xs :: "int list" and p r :: int
  assumes "Pre xs" "0 \<le> p" "p+1 \<le> r" "r+2 < Zlength xs"
    "Znth r xs 0 = 114" "Znth (r+1) xs 0 = 117"
    "Positional.sublist 0 p xs = [104,116,116,112] \<or> Positional.sublist 0 p xs = [102,116,112]"
  shows "Spec xs (Positional.sublist 0 p xs @ [58,47,47] @ Positional.sublist p r xs @ [46,114,117] @ [47] @ Positional.sublist (r+2) (Zlength xs) xs)"
proof -
  have rn: "r+1 < Zlength xs" using assms by linarith
  note dec = address_decomposition__address_semantics[OF assms(1-3) rn assms(5,6)]
  have clen: "Zlength (Positional.sublist (r+2) (Zlength xs) xs) = Zlength xs - (r+2)"
    by (rule Length.Zlength_sublist) (use assms in linarith)+
  have ctx: "LowercaseNonempty (Positional.sublist (r+2) (Zlength xs) xs)"
    using dec clen assms(4) by (auto simp: LowercaseNonempty_def)
  show ?thesis unfolding Spec_def
    by (rule restored_address_with_context__final_semantic[OF assms(7) _ ctx]) (use dec in auto)
qed

lemma address_spec_empty__address_semantics:
  fixes xs :: "int list" and p r :: int
  assumes "Pre xs" "0 \<le> p" "p+1 \<le> r" "r+2 = Zlength xs"
    "Znth r xs 0 = 114" "Znth (r+1) xs 0 = 117"
    "Positional.sublist 0 p xs = [104,116,116,112] \<or> Positional.sublist 0 p xs = [102,116,112]"
  shows "Spec xs (Positional.sublist 0 p xs @ [58,47,47] @ Positional.sublist p r xs @ [46,114,117])"
proof -
  have rn: "r+1 < Zlength xs" using assms by linarith
  note dec = address_decomposition__address_semantics[OF assms(1-3) rn assms(5,6)]
  have ctx: "Positional.sublist (r+2) (Zlength xs) xs = []"
    using assms(4) by (simp add: Positional.sublist_def)
  show ?thesis unfolding Spec_def
    by (rule restored_address_without_context__final_semantic[OF assms(7)]) (use dec ctx in auto)
qed

lemma address_length_context__address_semantics:
  fixes xs :: "int list" and p r i :: int
  assumes "0 \<le> p" "p \<le> r" "r+2 \<le> i" "i \<le> Zlength xs"
  shows "Zlength (Positional.sublist 0 p xs @ [58,47,47] @ Positional.sublist p r xs @ [46,114,117] @ [47] @ Positional.sublist (r+2) i xs) = i+5"
proof -
  have a: "Zlength (Positional.sublist 0 p xs) = p"
    by (rule Length.Zlength_sublist0) (use assms in linarith)+
  have b: "Zlength (Positional.sublist p r xs) = r-p"
    by (rule Length.Zlength_sublist) (use assms in linarith)+
  have c: "Zlength (Positional.sublist (r+2) i xs) = i-(r+2)"
    by (rule Length.Zlength_sublist) (use assms in linarith)+
  show ?thesis using a b c by (simp add: Positional.Zlength_def; linarith)
qed

lemma address_length_empty__address_semantics:
  fixes xs :: "int list" and p r :: int
  assumes "0 \<le> p" "p \<le> r" "r \<le> Zlength xs"
  shows "Zlength (Positional.sublist 0 p xs @ [58,47,47] @ Positional.sublist p r xs @ [46,114,117]) = r+6"
proof -
  have a: "Zlength (Positional.sublist 0 p xs) = p"
    by (rule Length.Zlength_sublist0) (use assms in linarith)+
  have b: "Zlength (Positional.sublist p r xs) = r-p"
    by (rule Length.Zlength_sublist) (use assms in linarith)+
  show ?thesis using a b by (simp add: Positional.Zlength_def; linarith)
qed

lemma rotate_resources__return_resources:
  assumes h: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.sepcon FunAssertion.SL.join P Q) R"
  shows "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.sepcon FunAssertion.SL.join R P) Q"
proof -
  obtain ab c where outer: "FunAssertion.SL.join ab c m"
    and ab: "ab \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P Q"
    and c: "c \<in> R"
    using h unfolding DerivedNamesSig.sepcon_def by auto
  obtain a b where inner: "FunAssertion.SL.join a b ab"
    and a: "a \<in> P" and b: "b \<in> Q"
    using ab unfolding DerivedNamesSig.sepcon_def by auto
  have ba: "FunAssertion.SL.join b a ab"
    using inner by (rule FunAssertion.SL.join_comm)
  obtain ac where ac: "FunAssertion.SL.join a c ac"
    and last: "FunAssertion.SL.join b ac m"
    using FunAssertion.SL.join_assoc[OF ba outer] by auto
  have ca: "FunAssertion.SL.join c a ac"
    using ac by (rule FunAssertion.SL.join_comm)
  have last': "FunAssertion.SL.join ac b m"
    using last by (rule FunAssertion.SL.join_comm)
  have first: "ac \<in> DerivedNamesSig.sepcon FunAssertion.SL.join R P"
    unfolding DerivedNamesSig.sepcon_def
    using ca c a by (auto intro: exI[where x=c] exI[where x=a])
  show ?thesis using last' first b
    unfolding DerivedNamesSig.sepcon_def
    by (auto intro: exI[where x=ac] exI[where x=b])
qed
end
