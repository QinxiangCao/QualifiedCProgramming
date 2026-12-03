import SimpleC.EE.kmp_rel_goal

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace SimpleC.EE.kmp_rel_proof_manual

open AUXLib
open MonadLib
open MonadLib.MonadErr
open MonadLib.Examples.kmp
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.SL.CNotation
open SimpleC.EE.kmp_rel_lib
open SimpleC.EE.kmp_rel_goal
open scoped SimpleC.SL.SAC
open scoped MonadNotation

local instance kmp_rel_proof_manualSacContext : SacContext :=
  ⟨naive_C_Rules⟩

theorem proof_of_inner_entail_wit_2 : inner_entail_wit_2 := by
  pre_process
  prop_apply (charArray.full_Zlength str_pre (n_low_level_spec + 1)
    (str0_low_level_spec ++ [0]))
  prop_apply (intArray.full_Zlength vnext_pre m_low_level_spec
    vnext0_low_level_spec)
  rw [Zlength_app] at *
  simp only [Zlength_cons, Zlength_nil] at *
  have saved := PreH1
  unfold inner_loop at PreH1
  err_unfold_loop in PreH1
  unfold inner_body at PreH1
  err_safe_step PreH1
  entailer!

theorem proof_of_inner_entail_wit_3 : inner_entail_wit_3 := by
  pre_process
  entailer!
  unfold inner_loop at *
  err_unfold_loop in PreH5
  unfold inner_body at PreH5
  err_safe_step PreH5
  change ListLib.Znth j (str0_low_level_spec ++ [0]) 0 ≠ ch at PreH2
  rw [ListLib.app_Znth1] at PreH2
  · have hne : ch ≠ ListLib.Znth j str0_low_level_spec 0 :=
      Ne.symm PreH2
    err_safe_choice_r PreH5
    err_safe_choice_r PreH5 <;> try omega
    unfold MonadLib.continue at PreH5
    err_prog_nf in PreH5
    exact PreH5
  · omega

theorem proof_of_inner_return_wit_2 : inner_return_wit_2 := by
  pre_process
  entailer!
  unfold inner_loop at PreH4
  err_unfold_loop in PreH4
  unfold inner_body at PreH4
  repeat (err_prog_nf in PreH4; err_safe_step PreH4)
  change ListLib.Znth j (str0_low_level_spec ++ [0]) 0 = ch at PreH1
  rw [ListLib.app_Znth1] at PreH1
  · have heq : ch = ListLib.Znth j str0_low_level_spec 0 := PreH1.symm
    err_safe_choice_l PreH4 <;> try omega
    unfold MonadLib.break at PreH4
    err_prog_nf in PreH4
    exact PreH4
  · omega

theorem proof_of_inner_return_wit_1 : inner_return_wit_1 := by
  pre_process
  entailer!
  unfold inner_loop at PreH5
  err_unfold_loop in PreH5
  unfold inner_body at PreH5
  err_safe_step PreH5
  change ListLib.Znth j (str0_low_level_spec ++ [0]) 0 ≠ ch at PreH2
  rw [ListLib.app_Znth1] at PreH2
  · have hne : ch ≠ ListLib.Znth j str0_low_level_spec 0 :=
      Ne.symm PreH2
    err_safe_choice_r PreH5
    err_safe_choice_l PreH5
    unfold MonadLib.break at PreH5
    err_prog_nf in PreH5
    exact PreH5
  · omega

theorem proof_of_constr_entail_wit_1 : constr_entail_wit_1 := by
  pre_process
  subst retval_2
  prop_apply (intArray.full_Zlength retval n_low_level_spec
    (replace_Znth 0 (0 : Int) l))
  Intros_p hreplace
  have hlen : Zlength l = n_low_level_spec := by
    simpa only [replace_Znth_length] using hreplace
  cases l with
  | nil => simp at hlen; omega
  | cons z tail =>
    simp only [replace_Znth] at hreplace
    change intArray.full retval n_low_level_spec ((0 : Int) :: tail) ** _ |-- _
    have hnTail : n_low_level_spec - 1 = Zlength tail := by
      simp only [Zlength_cons] at hlen
      omega
    have hprefix : sublist 0 1 ((0 : Int) :: tail) = [0] := by rfl
    have htail : sublist 1 n_low_level_spec ((0 : Int) :: tail) = tail := by
      rw [sublist_cons2 1 n_low_level_spec (0 : Int) tail
        (by omega) (by simp only [Zlength_cons]; omega)]
      exact sublist_self tail (n_low_level_spec - 1) hnTail
    Exists tail ([0] : List Int)
    have hsplit : naive_C_Rules.derivable1
        (intArray.full retval n_low_level_spec ((0 : Int) :: tail))
        (intArray.full retval 1 [(0 : Int)] **
          intArray.full (retval + 1 * intSize) (n_low_level_spec - 1) tail) := by
      simpa only [hprefix, htail] using
        intArray.full_split_to_full retval 1 n_low_level_spec
          ((0 : Int) :: tail) (by omega)
    sep_apply hsplit
    entailer!

theorem proof_of_constr_entail_wit_2 : constr_entail_wit_2 := by
  pre_process
  subst l0_2
  Exists l1 (vnext0_2 ++ [retval])
  prop_apply (intArray.full_Zlength vnext (i + 1)
    (replace_Znth i retval (vnext0_2 ++ [a])))
  Intros_p hlen
  have hvnextLen : Zlength vnext0_2 = i := by
    rw [Zlength_replace_Znth, Zlength_app] at hlen
    have hsingleton : Zlength ([a] : List Int) = 1 := by simp [Zlength]
    omega
  have hreplace : replace_Znth i retval (vnext0_2 ++ [a]) =
      vnext0_2 ++ [retval] := by
    rw [replace_Znth_app_r i retval vnext0_2 [a] (by omega)]
    rw [replace_Znth_nothing i vnext0_2 retval (by omega)]
    rw [hvnextLen]
    rw [Int.sub_self]
    rfl
  rw [hreplace]
  entailer!

theorem proof_of_constr_return_wit_1 : constr_return_wit_1 := by
  pre_process
  prop_apply (intArray.full_length (vnext_2 + i *
    (sizeof_front_end_type FET_int)) (n_low_level_spec - i) l0)
  Intros
  have hlen0 : Int.ofNat l0.length = n_low_level_spec - i := by assumption
  have hi : i = n_low_level_spec := by
    have hnonneg : 0 <= Int.ofNat l0.length := Int.natCast_nonneg _
    omega
  have hlenZero : Int.ofNat l0.length = 0 := by omega
  subst i
  have hl0 : l0 = [] := by
    apply List.eq_nil_of_length_eq_zero
    exact Int.ofNat_inj.mp (by simpa using hlenZero)
  subst l0
  prop_apply (charArray.full_Zlength patn_pre (n_low_level_spec + 1)
    (str_low_level_spec ++ [0]))
  Intros
  have hstr : Zlength str_low_level_spec = n_low_level_spec :=
    string_Zlength str_low_level_spec 0 n_low_level_spec (by assumption)
  Exists vnext0
  entailer!
  unfold constr_loop_from at PreH2
  rw [hstr] at PreH2
  err_unfold_loop in PreH2
  err_safe_choice_r PreH2 <;> try omega

theorem proof_of_constr_partial_solve_wit_5_pure :
    constr_partial_solve_wit_5_pure := by
  pre_process
  prop_apply (intArray.full_length vnext i vnext0)
  Intros_p Hvnext_len
  prop_apply (charArray.full_Zlength patn_pre (n_low_level_spec + 1)
    (str_low_level_spec ++ [0]))
  Intros_p Hstr
  have Hstr' : Zlength str_low_level_spec = n_low_level_spec :=
    string_Zlength str_low_level_spec 0 n_low_level_spec Hstr
  split_pures
  · dump_pre_spatial
    unfold constr_loop_from at PreH2
    rw [Hstr'] at PreH2
    err_unfold_loop in PreH2
    err_prog_nf in PreH2
    err_safe_choice_l PreH2 <;> try omega
  · dump_pre_spatial
    omega
  · dump_pre_spatial
    unfold constr_loop_from at PreH2
    rw [Hstr'] at PreH2
    err_unfold_loop in PreH2
    err_prog_nf in PreH2
    err_safe_choice_l PreH2 <;> try omega
    unfold constr_body at PreH2
    err_prog_nf in PreH2
    err_safe_step PreH2
    err_prog_nf in PreH2
    unfold constr_loop_from_after
    have hZnth : Znth i (str_low_level_spec ++ [0]) 0 =
        Znth i str_low_level_spec 0 := by
      change ListLib.Znth i (str_low_level_spec ++ [0]) 0 =
        ListLib.Znth i str_low_level_spec 0
      have hiZ : i < ListLib.Zlength str_low_level_spec := by
        change i < Zlength str_low_level_spec
        omega
      exact ListLib.app_Znth1 0 str_low_level_spec [0] i
        ⟨by omega, hiZ⟩
    rw [hZnth]
    unfold constr_loop_from
    rw [Hstr']
    exact PreH2

theorem proof_of_constr_which_implies_wit_1 :
    constr_which_implies_wit_1 := by
  pre_process
  prop_apply (intArray.full_length (vnext + i *
    (sizeof_front_end_type FET_int)) (n_low_level_spec - i) l0)
  Intros
  have hlen : Int.ofNat l0.length = n_low_level_spec - i := by assumption
  cases l0 with
  | nil => simp at hlen; omega
  | cons z tail =>
    Exists z tail
    rel_rw [intArray.full_unfold]
    have hvalid : naive_C_Rules.derivable1
        (intArray.storeA (vnext + i * intSize) 0 z)
        (naive_C_Rules.coq_prop
          ((Int.min_signed <= z ∧ z <= Int.max_signed) ∧
            SimpleC.SL.CommonAssertion.DerivedPredSig.valid_object naive_C_Rules.Arch (vnext + i * intSize) 4 4)) := by
      change naive_C_Rules.derivable1
        (store_int naive_C_Rules
          (vnext + i * intSize + 0 * intSize) z) _
      simpa only [Int.zero_mul, Int.add_zero] using
        valid_store_int naive_C_Rules
          (vnext + i * intSize + 0 * intSize) z
    prop_apply hvalid
    Intros_p hstore
    rcases hstore with ⟨⟨hzmin, hzmax⟩, hptr⟩
    have hseg : naive_C_Rules.derivable1
        (intArray.seg (vnext + i * intSize) 1 (n_low_level_spec - i) tail)
        (intArray.full (vnext + (i + 1) * intSize)
          (n_low_level_spec - (i + 1)) tail) := by
      have h := intArray.seg_to_full
        (vnext + i * intSize) 1 (n_low_level_spec - i) tail
      have hsize : intArray.elementStore.sizeA = intSize := rfl
      have haddr : vnext + i * intSize + 1 * intSize =
          vnext + (i + 1) * intSize := by
        rw [Int.add_mul]
        omega
      have hcount : n_low_level_spec - i - 1 =
          n_low_level_spec - (i + 1) := by omega
      rw [hsize, haddr, hcount] at h
      exact h
    sep_apply hseg
    entailer!
    simpa only [Int.zero_mul, Int.add_zero] using
      naive_C_Rules.toContext.derivable1_refl
        (SimpleC.SL.CommonAssertion.DerivedPredSig.store_bytes_Z naive_C_Rules.Endian naive_C_Rules (vnext + i * intSize) 4 z)

theorem proof_of_match_entail_wit_1 : match_entail_wit_1 := by
  pre_process
  subst retval
  subst retval_2
  entailer!

theorem proof_of_match_entail_wit_2 : match_entail_wit_2 := by
  pre_process
  prop_apply (charArray.full_Zlength patn_pre (n_low_level_spec + 1)
    (patn0_low_level_spec ++ [0]))
  Intros_p Hpatn
  have Hpatn' : Zlength patn0_low_level_spec = n_low_level_spec :=
    string_Zlength patn0_low_level_spec 0 n_low_level_spec Hpatn
  entailer!
  unfold match_loop_from_after applyf at PreH2
  err_prog_nf in PreH2
  have hle : retval_3 <= n_low_level_spec := by omega
  have hlt : retval_3 < n_low_level_spec :=
    Std.lt_of_le_of_ne hle PreH1
  err_safe_choice_r PreH2
  unfold MonadLib.continue at PreH2
  err_prog_nf in PreH2
  exact PreH2

theorem proof_of_match_return_wit_2 : match_return_wit_2 := by
  pre_process
  subst retval_3
  unfold match_loop_from_after applyf at PreH2
  prop_apply (charArray.full_Zlength patn_pre (n_low_level_spec + 1)
    (patn0_low_level_spec ++ [0]))
  Intros_p Hpatn
  have Hpatn' : Zlength patn0_low_level_spec = n_low_level_spec :=
    string_Zlength patn0_low_level_spec 0 n_low_level_spec Hpatn
  rw [Hpatn'] at PreH2
  Exists (some (i - n_low_level_spec + 1))
  entailer!
  err_prog_nf in PreH2
  err_safe_choice_l PreH2 <;> try omega
  unfold MonadLib.break at PreH2
  err_prog_nf in PreH2
  exact PreH2

theorem proof_of_match_return_wit_1 : match_return_wit_1 := by
  pre_process
  prop_apply (charArray.full_Zlength text_pre (m_low_level_spec + 1)
    (text0_low_level_spec ++ [0]))
  Intros_p Htext
  have Htext' : Zlength text0_low_level_spec = m_low_level_spec :=
    string_Zlength text0_low_level_spec 0 m_low_level_spec Htext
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

theorem proof_of_match_partial_solve_wit_4_pure :
    match_partial_solve_wit_4_pure := by
  pre_process
  prop_apply (charArray.full_Zlength text_pre (m_low_level_spec + 1)
    (text0_low_level_spec ++ [0]))
  Intros_p Htext
  have Htext' : Zlength text0_low_level_spec = m_low_level_spec :=
    string_Zlength text0_low_level_spec 0 m_low_level_spec Htext
  split_pures
  · dump_pre_spatial
    omega
  · dump_pre_spatial
    omega
  · dump_pre_spatial
    unfold match_loop_from at PreH2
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
    have hZnth : Znth i (text0_low_level_spec ++ [0]) 0 =
        Znth i text0_low_level_spec 0 := by
      change ListLib.Znth i (text0_low_level_spec ++ [0]) 0 =
        ListLib.Znth i text0_low_level_spec 0
      have hiZ : i < ListLib.Zlength text0_low_level_spec := by
        change i < Zlength text0_low_level_spec
        omega
      exact ListLib.app_Znth1 0 text0_low_level_spec [0] i
        ⟨by omega, hiZ⟩
    rw [hZnth]
    rw [Htext']
    err_safe_equiv

theorem proof_of_match_derive_high_level_spec_by_low_level_spec :
    match_derive_high_level_spec_by_low_level_spec := by
  pre_process
  have Hprefix : is_prefix_func vnext0_high_level_spec
      patn0_high_level_spec := by
    assumption
  Exists patn0_high_level_spec text0_high_level_spec
    vnext0_high_level_spec n_high_level_spec m_high_level_spec
  let prog := match_loop 0 patn0_high_level_spec text0_high_level_spec
    vnext0_high_level_spec
  Exists (fun r x => prog.nrm () r x)
  prop_apply (charArray.full_Zlength patn_pre (n_high_level_spec + 1)
    (patn0_high_level_spec ++ [0]))
  Intros_p Hpatn
  prop_apply (charArray.full_Zlength text_pre (m_high_level_spec + 1)
    (text0_high_level_spec ++ [0]))
  Intros_p Htext
  prop_apply (intArray.full_length vnext_pre n_high_level_spec
    vnext0_high_level_spec)
  Intros_p Hvnext
  have Hpatn' : Zlength patn0_high_level_spec = n_high_level_spec :=
    string_Zlength patn0_high_level_spec 0 n_high_level_spec Hpatn
  have Htext' : Zlength text0_high_level_spec = m_high_level_spec :=
    string_Zlength text0_high_level_spec 0 m_high_level_spec Htext
  have Hvnext' : Zlength vnext0_high_level_spec = n_high_level_spec := by
    exact Hvnext
  have Hnonempty : patn0_high_level_spec ≠ [] :=
    (Zlength_nonnil patn0_high_level_spec).mpr (by omega)
  have HvnextPatn : Zlength vnext0_high_level_spec =
      Zlength patn0_high_level_spec := by
    calc
      Zlength vnext0_high_level_spec = n_high_level_spec := Hvnext'
      _ = Zlength patn0_high_level_spec := Hpatn'.symm
  have Hsound := match_loop_sound 0 patn0_high_level_spec
    text0_high_level_spec vnext0_high_level_spec Hnonempty HvnextPatn Hprefix
  entailer!
  · apply Automation.apply_sepcon_adjoint_rule
    entailer!
    Intros ret retval
    have Hret : safeExec ATrue (MonadErr.ret ret)
        (fun r x => prog.nrm () r x) := by
      assumption
    rcases Hoare_safeexec_compose ATrue prog
        (fun res _ => match res with
          | some r => first_occur patn0_high_level_spec text0_high_level_spec r
          | none => no_occurance patn0_high_level_spec text0_high_level_spec)
        Hsound ATrue ret () Hret trivial with
      ⟨_, Hpost, _⟩
    cases ret with
    | none =>
        simp at Hpost
        Left
        Exists (-1 : Int)
        entailer!
    | some z =>
        simp at Hpost
        Right
        Exists z
        entailer!
        exact first_occur_nonneg patn0_high_level_spec
          text0_high_level_spec z Hnonempty Hpost
  · apply safeExec_monad_Atrue_finnal
    intro Herr
    exact Hsound.2 () trivial Herr

theorem proof_of_constr_derive_high_level_spec_by_low_level_spec :
    constr_derive_high_level_spec_by_low_level_spec := by
  pre_process
  prop_apply (charArray.full_Zlength patn_pre (n_high_level_spec + 1)
    (str_high_level_spec ++ [0]))
  Intros_p Hstr
  have Hstr' : Zlength str_high_level_spec = n_high_level_spec :=
    string_Zlength str_high_level_spec 0 n_high_level_spec Hstr
  have Hnonempty : str_high_level_spec ≠ [] :=
    (Zlength_nonnil str_high_level_spec).mpr (by omega)
  have Hsound := constr_loop_sound 0 str_high_level_spec Hnonempty
  Exists str_high_level_spec n_high_level_spec
  Exists (fun r x =>
    (constr_loop 0 str_high_level_spec).nrm () r x)
  entailer!
  · apply Automation.apply_sepcon_adjoint_rule
    entailer!
    Intros vnext retval
    Exists vnext retval
    entailer!
    have Hret : safeExec ATrue (MonadErr.ret vnext)
        (fun r x => (constr_loop 0 str_high_level_spec).nrm () r x) := by
      assumption
    rcases Hoare_safeexec_compose ATrue
        (constr_loop 0 str_high_level_spec)
        (fun vnext _ => is_prefix_func vnext str_high_level_spec /\
          Zlength vnext = Zlength str_high_level_spec)
        Hsound ATrue vnext () Hret trivial with
      ⟨_, ⟨Hprefix, _⟩, _⟩
    exact Hprefix
  · apply safeExec_monad_Atrue_finnal
    intro Herr
    exact Hsound.2 () trivial Herr

theorem proof_of_inner_derive_bind_spec_by_low_level_spec :
    inner_derive_bind_spec_by_low_level_spec := by
  pre_process
  prop_apply (charArray.full_Zlength str_pre (n_bind_spec + 1)
    (str0_bind_spec ++ [0]))
  Intros_p Hstr
  prop_apply (intArray.full_Zlength vnext_pre m_bind_spec
    vnext0_bind_spec)
  Intros_p Hvnext
  have Hstr' : Zlength str0_bind_spec = n_bind_spec :=
    string_Zlength str0_bind_spec 0 n_bind_spec Hstr
  have Hbind : safeExec ATrue
      (MonadErr.bind
        (inner_loop 0 str0_bind_spec vnext0_bind_spec ch_pre j_pre)
        f_bind_spec) X_bind_spec := by
    assumption
  rcases MonadLib.safeExec_bind
      (inner_loop 0 str0_bind_spec vnext0_bind_spec ch_pre j_pre)
      f_bind_spec ATrue X_bind_spec Hbind with
    ⟨X', Hinner, Hcontinue⟩
  Exists str0_bind_spec vnext0_bind_spec n_bind_spec m_bind_spec X'
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  entailer!
  Intros retval_2
  Exists retval_2
  unfold applyf
  entailer!

end SimpleC.EE.kmp_rel_proof_manual
