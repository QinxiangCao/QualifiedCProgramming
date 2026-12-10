theory P011_765A_neverending_competitions_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Unifysl.List_Func_ext"
begin

definition AirportName :: "int list \<Rightarrow> bool" where
  "AirportName a \<longleftrightarrow> Positional.Zlength a = 3 \<and>
    list_all (\<lambda>c. 65 \<le> c \<and> c \<le> 90) a"

definition ItineraryEndsAt ::
  "int list \<Rightarrow> (int list \<times> int list) list \<Rightarrow> int list \<Rightarrow> bool" where
  "ItineraryEndsAt home flights current \<longleftrightarrow>
    (\<exists>ordered locations.
      List_Func_ext.Permutation flights ordered \<and>
      Positional.Zlength locations = Positional.Zlength ordered + 1 \<and>
      Positional.Znth 0 locations [] = home \<and>
      (\<forall>i. 0 \<le> i \<and> i < Positional.Zlength ordered \<longrightarrow>
        fst (Positional.Znth i ordered ([], [])) = Positional.Znth i locations [] \<and>
        snd (Positional.Znth i ordered ([], [])) = Positional.Znth (i + 1) locations []) \<and>
      Positional.Znth (Positional.Zlength locations - 1) locations [] = current)"

definition Pre :: "int list \<Rightarrow> (int list \<times> int list) list \<Rightarrow> bool" where
  "Pre home flights \<longleftrightarrow>
    AirportName home \<and>
    1 \<le> Positional.Zlength flights \<and> Positional.Zlength flights \<le> 100 \<and>
    list_all (\<lambda>f. AirportName (fst f) \<and> AirportName (snd f) \<and>
      ((fst f = home \<and> snd f \<noteq> home) \<or>
       (fst f \<noteq> home \<and> snd f = home))) flights \<and>
    (\<exists>current. ItineraryEndsAt home flights current)"

definition Spec ::
  "int list \<Rightarrow> (int list \<times> int list) list \<Rightarrow> int list \<Rightarrow> bool" where
  "Spec home flights out \<longleftrightarrow>
    (out = [104, 111, 109, 101] \<and> ItineraryEndsAt home flights home) \<or>
    (out = [99, 111, 110, 116, 101, 115, 116] \<and>
      (\<exists>current. current \<noteq> home \<and> ItineraryEndsAt home flights current))"

lemma itinerary_endpoint_parity__return_parity:
  fixes home :: "int list" and flights :: "(int list \<times> int list) list"
    and current :: "int list"
  assumes flight_condition: "list_all (\<lambda>f.
    (fst f = home \<and> snd f \<noteq> home) \<or>
    (fst f \<noteq> home \<and> snd f = home)) flights"
    and itinerary: "ItineraryEndsAt home flights current"
  shows "current = home \<longleftrightarrow> Positional.Zlength flights mod 2 = 0"
proof -
  obtain ordered locations where perm: "List_Func_ext.Permutation flights ordered"
    and len: "Positional.Zlength locations = Positional.Zlength ordered + 1"
    and start: "Positional.Znth 0 locations [] = home"
    and edges: "\<forall>i. 0 \<le> i \<and> i < Positional.Zlength ordered \<longrightarrow>
      fst (Positional.Znth i ordered ([], [])) = Positional.Znth i locations [] \<and>
      snd (Positional.Znth i ordered ([], [])) = Positional.Znth (i + 1) locations []"
    and finish: "Positional.Znth (Positional.Zlength locations - 1) locations [] = current"
    using itinerary unfolding ItineraryEndsAt_def by blast
  have sets: "set flights = set ordered"
    using List_Func_ext.Permutation_mset[OF perm] by (metis set_mset_mset)
  have ordered_condition: "\<And>f. f \<in> set ordered \<Longrightarrow>
    (fst f = home \<and> snd f \<noteq> home) \<or>
    (fst f \<noteq> home \<and> snd f = home)"
    using flight_condition sets by (simp add: list_all_iff)
  have parity: "\<And>k::nat. k \<le> length ordered \<Longrightarrow>
    (Positional.Znth (int k) locations [] = home \<longleftrightarrow> int k mod 2 = 0)"
  proof -
    fix k :: nat
    show "k \<le> length ordered \<Longrightarrow>
      (Positional.Znth (int k) locations [] = home \<longleftrightarrow> int k mod 2 = 0)"
    proof (induction k)
      case 0
      then show ?case using start by simp
    next
      case (Suc k)
      have bound: "k < length ordered" using Suc.prems by simp
      have previous: "Positional.Znth (int k) locations [] = home \<longleftrightarrow> int k mod 2 = 0"
        using Suc.IH bound by simp
      have edge: "fst (Positional.Znth (int k) ordered ([], [])) = Positional.Znth (int k) locations [] \<and>
        snd (Positional.Znth (int k) ordered ([], [])) = Positional.Znth (int k + 1) locations []"
        using edges bound by simp
      have member: "Positional.Znth (int k) ordered ([], []) \<in> set ordered"
        using bound by (simp add: Positional.Znth_def)
      have alternate: "Positional.Znth (int k + 1) locations [] = home \<longleftrightarrow>
        Positional.Znth (int k) locations [] \<noteq> home"
        using ordered_condition[OF member] edge by auto
      have arithmetic: "(int k + 1) mod 2 = 0 \<longleftrightarrow> int k mod 2 \<noteq> 0"
        by presburger
      show ?case using previous alternate arithmetic by (simp add: add.commute)
    qed
  qed
  have plen: "length flights = length ordered"
    by (rule List_Func_ext.Permutation_length[OF perm])
  have endpoint: "Positional.Znth (int (length ordered)) locations [] = current"
    using finish len by simp
  show ?thesis using parity[of "length ordered"] endpoint plen by simp
qed

end
