theory Float_Representation
  imports CompCert_Lib.Coqlib "./IEEE754Compat"
begin

text \<open>Representation of Flocq SpecFloat.digits2_pos and Binary.nan_pl.
  The payload retains Rocq positive's HOL num carrier; conversion is confined
  to the digit-count comparison. These are Isabelle support declarations.\<close>

fun qcp_payload_digits :: "positive \<Rightarrow> nat" where
  "qcp_payload_digits Num.One = 1"
| "qcp_payload_digits (Num.Bit0 p) = Suc (qcp_payload_digits p)"
| "qcp_payload_digits (Num.Bit1 p) = Suc (qcp_payload_digits p)"

definition qcp_nan_pl :: "int \<Rightarrow> positive \<Rightarrow> bool" where
  "qcp_nan_pl precision payload \<longleftrightarrow> int (qcp_payload_digits payload) < precision"

lemma qcp_payload_digits_positive: "0 < qcp_payload_digits p"
  by (cases p) simp_all

lemma qcp_payload_fits_digits: "nat_of_num p < (2::nat) ^ qcp_payload_digits p"
proof (induction p)
  case One
  show ?case by (simp add: qcp_payload_digits.simps nat_of_num.simps)
next
  case (Bit0 p)
  then show ?case
    by (simp only: qcp_payload_digits.simps nat_of_num.simps power_Suc; presburger)
next
  case (Bit1 p)
  then show ?case
    by (simp only: qcp_payload_digits.simps nat_of_num.simps power_Suc; presburger)
qed

end
