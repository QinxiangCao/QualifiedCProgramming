theory Sound_Classical_Trivial
  imports "../Semantics/Trivial"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/Sound/Sound_Classical_Trivial.v
  Rocq SHA-256: D8722427DA201FDABAB822D719C2FDB478CE805AEF39BC82D81521F3221FC56C
  Lean: Lean/unifysl/Unifysl/MinimumLogic/Sound/Sound_Classical_Trivial.lean
  Lean SHA-256: 5CED516B7908EDEFC41C25F84113B6EEAD8592E298D67B80E613B2E2BB5DD28A
\<close>

context TrivialMinimumSemantics
begin

lemma sound_modus_ponens:
  assumes hi: "m |= (x \<longrightarrow>\<^sub>p y)"
    and hx: "m |= x"
  shows "m |= y"
proof -
  have "(m |= x) \<longrightarrow> (m |= y)"
    using sat_impp[where m=m and x=x and y=y] hi by blast
  then show ?thesis using hx by blast
qed

lemma sound_axiom1:
  shows "m |= (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
proof -
  show ?thesis
  proof (rule iffD2[OF sat_impp[where m=m and x=x and y="y \<longrightarrow>\<^sub>p x"]])
    show "(m |= x) \<longrightarrow>
        (m |= (y \<longrightarrow>\<^sub>p x))"
    proof
      assume hx: "m |= x"
      show "m |= (y \<longrightarrow>\<^sub>p x)"
      proof (rule iffD2[OF sat_impp[where m=m and x=y and y=x]])
        show "(m |= y) \<longrightarrow> (m |= x)"
          using hx by blast
      qed
    qed
  qed
qed

lemma sound_axiom2:
  shows "m |= ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
proof -
  show ?thesis
  proof (rule iffD2[OF sat_impp[where m=m and x="x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)"
      and y="(x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)"]])
    show "(m |= (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>
        (m |= ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
    proof
      assume hA: "m |= (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
      show "m |= ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
      proof (rule iffD2[OF sat_impp[where m=m and x="x \<longrightarrow>\<^sub>p y" and y="x \<longrightarrow>\<^sub>p z"]])
        show "(m |= (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>
            (m |= (x \<longrightarrow>\<^sub>p z))"
        proof
          assume hB: "m |= (x \<longrightarrow>\<^sub>p y)"
          show "m |= (x \<longrightarrow>\<^sub>p z)"
          proof (rule iffD2[OF sat_impp[where m=m and x=x and y=z]])
            show "(m |= x) \<longrightarrow> (m |= z)"
            proof
              assume hx: "m |= x"
              have hyz: "m |= (y \<longrightarrow>\<^sub>p z)"
                using iffD1[OF sat_impp[where m=m and x=x and y="y \<longrightarrow>\<^sub>p z"] hA]
                  hx by blast
              have hy: "m |= y"
                using iffD1[OF sat_impp[where m=m and x=x and y=y] hB]
                  hx by blast
              show "m |= z"
                using iffD1[OF sat_impp[where m=m and x=y and y=z] hyz]
                  hy by blast
            qed
          qed
        qed
      qed
    qed
  qed
qed

end

end
