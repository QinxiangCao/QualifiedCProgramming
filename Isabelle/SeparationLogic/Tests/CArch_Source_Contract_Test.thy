theory CArch_Source_Contract_Test imports "SimpleC_SL.CArch" begin

text \<open>Public source signatures and internal representation obligations
  are checked separately. Vector result validity remains explicit.\<close>

lemma source_arch_law_budget:
  fixes size :: nat and alignment maximum :: int
  shows
  "CArchSig size alignment maximum \<longleftrightarrow>
    0 < int size \<and> (\<exists>k::nat. alignment=2^k) \<and>
    0 \<le> maximum \<and> maximum < 2^(8*size)"
  by (simp add: CArchSig_def)

interpretation broad_arch: CArchSig 16 1 0
  by unfold_locales (auto intro!: exI[where x=0])

lemma source_arch_does_not_require_standard_width: "(16::nat) \<noteq> 4 \<and> (16::nat) \<noteq> 8"
  by simp

lemma source_endian_law_budget:
  "CEndianSig decode encode \<longleftrightarrow>
   (\<forall>n xs ys. vector_wf n xs \<longrightarrow> vector_wf n ys \<longrightarrow>
     byte_vector_eqm n xs ys \<longrightarrow> decode n xs = decode n ys) \<and>
   (\<forall>n v. decode n (encode v n) = v mod (2^(8*n))) \<and>
   (\<forall>x. decode 1 [x] = x mod 256) \<and>
   (\<forall>n v. vector_wf n (encode v n))"
  by (simp add: CEndianSig_def)

context CEndianSig
begin

lemma computed_endian_interface:
  "CEndianSig_Internal byte_vector_eqm n_bytes_to_Z Z_to_n_bytes
    merge_n_bytes merge_short merge_int merge_int64"
  by (rule source_internal_endian)

lemma decoder_range_requires_only_source_laws:
  "vector_wf n xs \<Longrightarrow>
    0 \<le> n_bytes_to_Z n xs \<and> n_bytes_to_Z n xs < 2^(8*n)"
  by (rule n_bytes_to_Z_range)

end

ML \<open>
  val _ = List.app (fn th =>
    if null (Thm_Deps.all_oracles [th]) then ()
    else error "Endian interface derivation depends on an oracle")
    @{thms CEndianSig.source_internal_endian CEndianSig.n_bytes_to_Z_range};
\<close>

definition source_endian_laws where
  "source_endian_laws eqm decode encode merge m2 m4 m8 \<longleftrightarrow>
   (\<forall>n v1 v2. vector_wf n v1 \<longrightarrow> vector_wf n v2 \<longrightarrow>
     eqm n v1 v2 \<longrightarrow> decode n v1=decode n v2) \<and>
   (\<forall>n v. decode n (encode v n)=v mod (2^(8*n))) \<and>
   (\<forall>n vs. vector_wf n vs \<longrightarrow> merge n vs (decode n vs)) \<and>
   (\<forall>x y. Byte.eqm x y \<longleftrightarrow> merge 1 [x] y) \<and>
   (\<forall>x1 x2 y. m2 x1 x2 y \<longleftrightarrow> merge 2 [x1,x2] y) \<and>
   (\<forall>x1 x2 x3 x4 y. m4 x1 x2 x3 x4 y \<longleftrightarrow> merge 4 [x1,x2,x3,x4] y) \<and>
   (\<forall>x1 x2 x3 x4 x5 x6 x7 x8 y. m8 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
     merge 8 [x1,x2,x3,x4,x5,x6,x7,x8] y) \<and>
   (\<forall>x1 x2 y1 y2 v. Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow>
     m2 x1 x2 v \<longrightarrow> m2 y1 y2 v) \<and>
   (\<forall>x1 x2 x3 x4 y1 y2 y3 y4 v. Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow>
     Byte.eqm x3 y3 \<longrightarrow> Byte.eqm x4 y4 \<longrightarrow>
     m4 x1 x2 x3 x4 v \<longrightarrow> m4 y1 y2 y3 y4 v) \<and>
   (\<forall>x1 x2 x3 x4 x5 x6 x7 x8 y1 y2 y3 y4 y5 y6 y7 y8 v.
     Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow> Byte.eqm x3 y3 \<longrightarrow>
     Byte.eqm x4 y4 \<longrightarrow> Byte.eqm x5 y5 \<longrightarrow> Byte.eqm x6 y6 \<longrightarrow>
     Byte.eqm x7 y7 \<longrightarrow> Byte.eqm x8 y8 \<longrightarrow>
     m8 x1 x2 x3 x4 x5 x6 x7 x8 v \<longrightarrow> m8 y1 y2 y3 y4 y5 y6 y7 y8 v) \<and>
   (\<forall>x1 x2 v v'. v mod 2^16=v' mod 2^16 \<longrightarrow> m2 x1 x2 v \<longrightarrow> m2 x1 x2 v') \<and>
   (\<forall>x1 x2 x3 x4 v v'. v mod 2^32=v' mod 2^32 \<longrightarrow>
     m4 x1 x2 x3 x4 v \<longrightarrow> m4 x1 x2 x3 x4 v') \<and>
   (\<forall>x1 x2 x3 x4 x5 x6 x7 x8 v v'. v mod 2^64=v' mod 2^64 \<longrightarrow>
     m8 x1 x2 x3 x4 x5 x6 x7 x8 v \<longrightarrow> m8 x1 x2 x3 x4 x5 x6 x7 x8 v')"

definition source_vector_completeness where
  "source_vector_completeness eqm encode merge \<longleftrightarrow>
    (\<forall>n xs ys. eqm n xs ys \<longrightarrow> vector_wf n xs \<and> vector_wf n ys) \<and>
    (\<forall>v n. vector_wf n (encode v n)) \<and>
    (\<forall>n xs v. merge n xs v \<longrightarrow> vector_wf n xs)"

lemma internal_endian_law_budget:
  "CEndianSig_Internal eqm decode encode merge m2 m4 m8 \<longleftrightarrow>
    source_endian_laws eqm decode encode merge m2 m4 m8 \<and>
    source_vector_completeness eqm encode merge"
proof
  assume h: "CEndianSig_Internal eqm decode encode merge m2 m4 m8"
  interpret E: CEndianSig_Internal eqm decode encode merge m2 m4 m8 by (rule h)
  show "source_endian_laws eqm decode encode merge m2 m4 m8 \<and>
    source_vector_completeness eqm encode merge"
    unfolding source_endian_laws_def source_vector_completeness_def
    apply (intro conjI)
    subgoal by (meson E.eqm_bytes_to_Z_eq)
    subgoal by (meson E.Z_to_n_bytes_to_Z)
    subgoal by (meson E.merge_n_bytes_self)
    subgoal by (meson E.merge_byte_equiv_merge_n_bytes)
    subgoal by (meson E.merge_short_equiv_merge_n_bytes)
    subgoal by (meson E.merge_int_equiv_merge_n_bytes)
    subgoal by (meson E.merge_int64_equiv_merge_n_bytes)
    subgoal by (meson E.merge_short_eqm)
    subgoal by (meson E.merge_int_eqm)
    subgoal by (meson E.merge_int64_eqm)
    subgoal by (meson E.merge_short_value_eqm)
    subgoal by (meson E.merge_int_value_eqm)
    subgoal by (meson E.merge_int64_value_eqm)
    subgoal by (meson E.bytes_eqm_wf_left E.bytes_eqm_wf_right)
    subgoal by (meson E.Z_to_n_bytes_wf)
    subgoal by (meson E.merge_n_bytes_wf)
    done
next
  assume h: "source_endian_laws eqm decode encode merge m2 m4 m8 \<and>
    source_vector_completeness eqm encode merge"
  show "CEndianSig_Internal eqm decode encode merge m2 m4 m8"
    using h
    unfolding CEndianSig_Internal_def source_endian_laws_def source_vector_completeness_def
    apply (elim conjE)
    apply (intro conjI)
    apply (meson)+
    done
qed

end
