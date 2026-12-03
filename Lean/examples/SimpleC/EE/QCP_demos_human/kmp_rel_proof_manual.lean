import SimpleC.EE.QCP_demos_human.kmp_rel_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.kmp_rel_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
open SimpleC.EE.QCP_demos_LLM.kmp_rel_lib

open MonadLib MonadLib.MonadErr MonadLib.Examples.kmp
open scoped MonadNotation
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev charArray := naive_C_Rules.CharArray
private noncomputable abbrev proofRules : AggregateRules := { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray = naive_C_Rules.IntArray := rfl
private theorem char_context_eq : proofRules.CharArray = naive_C_Rules.CharArray := rfl


theorem proof_of_inner_entail_wit_2 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_entail_wit_2
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (charArray.full_Zlength str (n + 1)
    (str0 ++ [0]))
  prop_apply (intArray.full_Zlength vnext m
    vnext0)
  rw [Zlength_app] at *
  simp only [Zlength_cons, Zlength_nil] at *
  have saved := PreH1
  unfold inner_loop at PreH1
  err_unfold_loop in PreH1
  unfold inner_body at PreH1
  err_safe_step PreH1
  entailer!

theorem proof_of_inner_entail_wit_3 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_entail_wit_3 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_entail_wit_3
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  entailer!
  unfold inner_loop at *
  err_unfold_loop in PreH5
  unfold inner_body at PreH5
  err_safe_step PreH5
  change ListLib.Znth j (str0 ++ [0]) 0 ≠ ch at PreH2
  rw [ListLib.app_Znth1] at PreH2
  · have hne : ch ≠ ListLib.Znth j str0 0 :=
      Ne.symm PreH2
    err_safe_choice_r PreH5
    err_safe_choice_r PreH5 <;> try omega
    unfold MonadLib.continue at PreH5
    err_prog_nf in PreH5
    exact PreH5
  · omega

theorem proof_of_inner_return_wit_1 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_return_wit_1
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  entailer!
  unfold inner_loop at PreH5
  err_unfold_loop in PreH5
  unfold inner_body at PreH5
  err_safe_step PreH5
  change ListLib.Znth j (str0 ++ [0]) 0 ≠ ch at PreH2
  rw [ListLib.app_Znth1] at PreH2
  · have hne : ch ≠ ListLib.Znth j str0 0 :=
      Ne.symm PreH2
    err_safe_choice_r PreH5
    err_safe_choice_l PreH5
    unfold MonadLib.break at PreH5
    err_prog_nf in PreH5
    exact PreH5
  · omega

theorem proof_of_inner_return_wit_2 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_return_wit_2 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_return_wit_2
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  entailer!
  unfold inner_loop at PreH4
  err_unfold_loop in PreH4
  unfold inner_body at PreH4
  repeat (err_prog_nf in PreH4; err_safe_step PreH4)
  change ListLib.Znth j (str0 ++ [0]) 0 = ch at PreH1
  rw [ListLib.app_Znth1] at PreH1
  · have heq : ch = ListLib.Znth j str0 0 := PreH1.symm
    err_safe_choice_l PreH4 <;> try omega
    unfold MonadLib.break at PreH4
    err_prog_nf in PreH4
    exact PreH4
  · omega

theorem proof_of_constr_entail_wit_1 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_entail_wit_1
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (intArray.full_Zlength retval n
    (replace_Znth 0 (0 : Int) l))
  Intros_p hreplace
  have hlen : Zlength l = n := by
    simpa only [Zlength_replace_Znth] using hreplace
  cases l with
  | nil => simp at hlen; omega
  | cons z tail =>
    simp only [replace_Znth] at hreplace
    change intArray.full retval n ((0 : Int) :: tail) ** _ |-- _
    have hnTail : n - 1 = Zlength tail := by
      simp only [Zlength_cons] at hlen
      omega
    have hprefix : sublist 0 1 ((0 : Int) :: tail) = [0] := by rfl
    have htail : sublist 1 n ((0 : Int) :: tail) = tail := by
      rw [sublist_cons2 1 n (0 : Int) tail
        (by omega) (by simp only [Zlength_cons]; omega)]
      exact sublist_self tail (n - 1) hnTail
    Exists ([0] : List Int) tail
    have hsplit : naive_C_Rules.derivable1
        (intArray.full retval n ((0 : Int) :: tail))
        (intArray.full retval 1 [(0 : Int)] **
          intArray.full (retval + 1 * 4) (n - 1) tail) := by
      simpa only [hprefix, htail] using
        intArray.full_split_to_full retval 1 n
          ((0 : Int) :: tail) (by omega)
    sep_apply hsplit
    entailer!

theorem proof_of_constr_entail_wit_2 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_entail_wit_2
  simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (intArray.full_Zlength vnext (i+1) (replace_Znth i retval (vnext0 ++ [a])))
  Intros_p hlen
  have hvnextLen : Zlength vnext0 = i := by
    rw [Zlength_replace_Znth, Zlength_app, Zlength_cons, Zlength_nil] at hlen
    omega
  have hreplace : replace_Znth i retval (vnext0 ++ [a]) = vnext0 ++ [retval] := by
    rw [replace_Znth_app_r i retval vnext0 [a] (by omega),
      replace_Znth_nothing i vnext0 retval (by omega), hvnextLen, Int.sub_self]
    rfl
  rw [hreplace]
  Exists (vnext0 ++ [retval]) l1
  entailer!

theorem proof_of_constr_return_wit_1 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_return_wit_1
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (intArray.full_length (vnext + i *
    4) (n - i) l0)
  Intros
  have hlen0 : Int.ofNat l0.length = n - i := by assumption
  have hi : i = n := by
    have hnonneg : 0 <= Int.ofNat l0.length := Int.natCast_nonneg _
    omega
  have hlenZero : Int.ofNat l0.length = 0 := by omega
  subst i
  have hl0 : l0 = [] := by
    apply List.eq_nil_of_length_eq_zero
    exact Int.ofNat_inj.mp (by simpa using hlenZero)
  subst l0
  prop_apply (charArray.full_Zlength patn (n + 1)
    (str ++ [0]))
  Intros
  have hstr : Zlength str = n :=
    SimpleC.EE.kmp_rel_lib.string_Zlength str 0 n (by assumption)
  Exists vnext0
  entailer!
  unfold constr_loop_from at PreH2
  rw [hstr] at PreH2
  err_unfold_loop in PreH2
  err_safe_choice_r PreH2 <;> try omega

theorem proof_of_constr_partial_solve_wit_5_pure : SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_partial_solve_wit_5_pure := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_partial_solve_wit_5_pure
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (intArray.full_length vnext i vnext0)
  Intros_p Hvnext_len
  prop_apply (charArray.full_Zlength patn (n + 1)
    (str ++ [0]))
  Intros_p Hstr
  have Hstr' : Zlength str = n :=
    SimpleC.EE.kmp_rel_lib.string_Zlength str 0 n Hstr
  split_pures <;> dump_pre_spatial
  all_goals first
    | omega
    | unfold constr_loop_from at PreH2
      rw [Hstr'] at PreH2
      err_unfold_loop in PreH2
      err_prog_nf in PreH2
      err_safe_choice_l PreH2 <;> try omega
      unfold constr_body at PreH2
      err_prog_nf in PreH2
      err_safe_step PreH2
      err_prog_nf in PreH2
      unfold constr_loop_from_after
      have hZnth : Znth i (str ++ [0]) 0 =
          Znth i str 0 := by
        change ListLib.Znth i (str ++ [0]) 0 =
          ListLib.Znth i str 0
        have hiZ : i < ListLib.Zlength str := by
          change i < Zlength str
          omega
        exact ListLib.app_Znth1 0 str [0] i
          ⟨by omega, hiZ⟩
      rw [hZnth]
      unfold constr_loop_from
      rw [Hstr']
      exact PreH2

theorem proof_of_match_entail_wit_1 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_entail_wit_1
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process

theorem proof_of_match_entail_wit_2 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_entail_wit_2 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_entail_wit_2
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (charArray.full_Zlength patn (n + 1)
    (patn0 ++ [0]))
  Intros_p Hpatn
  have Hpatn' : Zlength patn0 = n :=
    SimpleC.EE.kmp_rel_lib.string_Zlength patn0 0 n Hpatn
  entailer!
  unfold match_loop_from_after applyf at PreH2
  err_prog_nf in PreH2
  have hle : retval <= n := by omega
  have hlt : retval < n :=
    Std.lt_of_le_of_ne hle PreH1
  err_safe_choice_r PreH2
  unfold MonadLib.continue at PreH2
  err_prog_nf in PreH2
  exact PreH2

theorem proof_of_match_return_wit_1 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_return_wit_1
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (charArray.full_Zlength text (m + 1)
    (text0 ++ [0]))
  Intros_p Htext
  have Htext' : Zlength text0 = m :=
    SimpleC.EE.kmp_rel_lib.string_Zlength text0 0 m Htext
  Exists (none : Option Int)
  entailer!
  unfold match_loop_from at PreH2
  rw [Htext'] at PreH2
  err_unfold_loop in PreH2
  err_prog_nf in PreH2
  err_safe_choice_r PreH2 <;> try omega
  unfold MonadLib.continue at PreH2
  err_prog_nf in PreH2
  exact PreH2

theorem proof_of_match_return_wit_2 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_return_wit_2 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_return_wit_2
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  subst retval
  unfold match_loop_from_after applyf at PreH2
  prop_apply (charArray.full_Zlength patn (n + 1)
    (patn0 ++ [0]))
  Intros_p Hpatn
  have Hpatn' : Zlength patn0 = n :=
    SimpleC.EE.kmp_rel_lib.string_Zlength patn0 0 n Hpatn
  rw [Hpatn'] at PreH2
  Exists (some (i - n + 1))
  entailer!
  err_prog_nf in PreH2
  err_safe_choice_l PreH2 <;> try omega
  unfold MonadLib.break at PreH2
  err_prog_nf in PreH2
  exact PreH2

theorem proof_of_match_partial_solve_wit_4_pure : SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_partial_solve_wit_4_pure
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (charArray.full_Zlength text (m + 1)
    (text0 ++ [0]))
  Intros_p Htext
  have Htext' : Zlength text0 = m :=
    SimpleC.EE.kmp_rel_lib.string_Zlength text0 0 m Htext
  split_pures <;> dump_pre_spatial
  all_goals first
    | omega
    | unfold match_loop_from at PreH2
      rw [Htext'] at PreH2
      err_unfold_loop in PreH2
      err_prog_nf in PreH2
      err_safe_choice_l PreH2 <;> try omega
      unfold match_body at PreH2
      rw [Htext'] at PreH2
      err_prog_nf in PreH2
      err_safe_step PreH2
      err_prog_nf in PreH2
      unfold match_loop_from_after
      unfold match_body
      have hZnth : Znth i (text0 ++ [0]) 0 =
          Znth i text0 0 := by
        change ListLib.Znth i (text0 ++ [0]) 0 =
          ListLib.Znth i text0 0
        have hiZ : i < ListLib.Zlength text0 := by
          change i < Zlength text0
          omega
        exact ListLib.app_Znth1 0 text0 [0] i
          ⟨by omega, hiZ⟩
      rw [hZnth]
      rw [Htext']
      err_safe_equiv

theorem proof_of_match_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.match_low_level_spec_entail_high_level_spec
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  pre_process
  have Hprefix : is_prefix_func vnext0
      patn0 := by
    assumption
  Exists patn0 text0
    vnext0 n m
  let prog := match_loop 0 patn0 text0
    vnext0
  Exists (fun r x => prog.nrm () r x)
  prop_apply (charArray.full_Zlength patn (n + 1)
    (patn0 ++ [0]))
  Intros_p Hpatn
  prop_apply (charArray.full_Zlength text (m + 1)
    (text0 ++ [0]))
  Intros_p Htext
  prop_apply (intArray.full_length vnext n
    vnext0)
  Intros_p Hvnext
  have Hpatn' : Zlength patn0 = n :=
    SimpleC.EE.kmp_rel_lib.string_Zlength patn0 0 n Hpatn
  have Htext' : Zlength text0 = m :=
    SimpleC.EE.kmp_rel_lib.string_Zlength text0 0 m Htext
  have Hvnext' : Zlength vnext0 = n := by
    exact Hvnext
  have Hnonempty : patn0 ≠ [] :=
    (Zlength_nonnil patn0).mpr (by omega)
  have HvnextPatn : Zlength vnext0 =
      Zlength patn0 := by
    calc
      Zlength vnext0 = n := Hvnext'
      _ = Zlength patn0 := Hpatn'.symm
  have Hsound := match_loop_sound 0 patn0
    text0 vnext0 Hnonempty HvnextPatn Hprefix
  entailer!
  · apply Automation.allp_right_rule
    intro retval
    apply Automation.apply_sepcon_adjoint_rule
    entailer!
    Intros ret
    have Hret : safeExec ATrue (MonadErr.ret ret)
        (fun r x => prog.nrm () r x) := by
      assumption
    rcases Hoare_safeexec_compose ATrue prog
        (fun res _ => match res with
          | some r => first_occur patn0 text0 r
          | none => no_occurance patn0 text0)
        Hsound ATrue ret () Hret trivial with
      ⟨_, Hpost, _⟩
    cases ret with
    | none =>
        simp at Hpost
        Left
        entailer!
    | some z =>
        simp only at Hpost
        have he : retval = z := by assumption
        subst retval
        have hz := SimpleC.EE.kmp_rel_lib.first_occur_nonneg patn0 text0 z Hnonempty Hpost
        Right
        entailer!
  · apply safeExec_monad_Atrue_finnal
    intro Herr
    exact Hsound.2 () trivial Herr

theorem proof_of_constr_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_low_level_spec_entail_high_level_spec
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  pre_process
  prop_apply (charArray.full_Zlength patn (n + 1)
    (str ++ [0]))
  Intros_p Hstr
  have Hstr' : Zlength str = n :=
    SimpleC.EE.kmp_rel_lib.string_Zlength str 0 n Hstr
  have Hnonempty : str ≠ [] :=
    (Zlength_nonnil str).mpr (by omega)
  have Hsound := constr_loop_sound 0 str Hnonempty
  Exists str n
  Exists (fun r x =>
    (constr_loop 0 str).nrm () r x)
  entailer!
  · apply Automation.allp_right_rule
    intro retval
    apply Automation.apply_sepcon_adjoint_rule
    entailer!
    Intros vnext
    Exists vnext
    entailer!
    have Hret : safeExec ATrue (MonadErr.ret vnext)
        (fun r x => (constr_loop 0 str).nrm () r x) := by
      assumption
    rcases Hoare_safeexec_compose ATrue
        (constr_loop 0 str)
        (fun vnext _ => is_prefix_func vnext str /\
          Zlength vnext = Zlength str)
        Hsound ATrue vnext () Hret trivial with
      ⟨_, ⟨Hprefix, _⟩, _⟩
    exact Hprefix
  · apply safeExec_monad_Atrue_finnal
    intro Herr
    exact Hsound.2 () trivial Herr

theorem proof_of_inner_low_level_spec_entail_bind_spec : SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_low_level_spec_entail_bind_spec := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.inner_low_level_spec_entail_bind_spec
  try simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  pre_process
  prop_apply (charArray.full_Zlength str (n + 1)
    (str0 ++ [0]))
  Intros_p Hstr
  prop_apply (intArray.full_Zlength vnext m
    vnext0)
  Intros_p Hvnext
  have Hstr' : Zlength str0 = n :=
    SimpleC.EE.kmp_rel_lib.string_Zlength str0 0 n Hstr
  have Hbind : safeExec ATrue
      (MonadErr.bind
        (inner_loop 0 str0 vnext0 ch j)
        f) X := by
    assumption
  rcases MonadLib.safeExec_bind
      (inner_loop 0 str0 vnext0 ch j)
      f ATrue X Hbind with
    ⟨X', Hinner, Hcontinue⟩
  Exists str0 vnext0 n m X'
  entailer!
  apply Automation.allp_right_rule
  intro retval_2
  apply Automation.apply_sepcon_adjoint_rule
  entailer!

theorem proof_of_constr_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_which_implies_wit_1 := by
  unfold SimpleC.EE.QCP_demos_human.kmp_rel_goal.constr_which_implies_wit_1
  simp only [array_context_eq, char_context_eq, CNotationSig.sizeof_int]
  left
  pre_process
  prop_apply (intArray.full_length (vnext + i *
    4) (n - i) l0)
  Intros
  have hlen : Int.ofNat l0.length = n - i := by assumption
  cases l0 with
  | nil => simp at hlen; omega
  | cons z tail =>
    Exists z tail
    rel_rw [intArray.full_unfold]
    have hvalid : naive_C_Rules.derivable1
        (intArray.storeA (vnext + i * 4) 0 z)
        (naive_C_Rules.coq_prop
          ((Int.min_signed <= z ∧ z <= Int.max_signed) ∧
            isvalidptr_int (vnext + i * 4))) := by
      intro state h
      have hv := valid_store_int naive_C_Rules
        (vnext + i * 4 + 0 * 4) z state h
      refine ⟨hv.1, ?_⟩
      rcases hv.2 with ⟨⟨hlo, _, hhi⟩, halign⟩
      exact ⟨by simpa only [Int.zero_mul, Int.add_zero] using hlo,
        by change vnext + i * 4 + 3 ≤ 4294967295; change vnext + i * 4 + 0 * 4 + 4 - 1 ≤ 4294967295 at hhi; omega,
        by simpa only [Int.zero_mul, Int.add_zero, SimpleC.SL.CArch.CArchSig.aligned,
          Z.modulo, aligned_4, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 4)] using halign⟩
    prop_apply hvalid
    Intros_p hstore
    rcases hstore with ⟨⟨hzmin, hzmax⟩, hptr⟩
    have hseg : naive_C_Rules.derivable1
        (intArray.seg (vnext + i * 4) 1 (n - i) tail)
        (intArray.full (vnext + (i + 1) * 4)
          (n - (i + 1)) tail) := by
      have h := intArray.seg_to_full
        (vnext + i * 4) 1 (n - i) tail
      have hsize : intArray.elementStore.sizeA = 4 := rfl
      have haddr : vnext + i * 4 + 1 * 4 =
          vnext + (i + 1) * 4 := by
        rw [Int.add_mul]
        omega
      have hcount : n - i - 1 =
          n - (i + 1) := by omega
      rw [hsize, haddr, hcount] at h
      exact h
    sep_apply hseg
    entailer!
    intro state hbytes
    simpa only [Int.zero_mul, Int.add_zero] using hbytes
    all_goals
      rename_i hraw
      simpa only [Int.zero_mul, Int.add_zero] using hraw

end SimpleC.EE.QCP_demos_human.kmp_rel_proof_manual
