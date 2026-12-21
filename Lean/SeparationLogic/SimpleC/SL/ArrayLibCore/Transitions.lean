import SimpleC.SL.ArrayLibCore.Automation

namespace SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib

open AUXLib
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.Mem
open Unifysl.LogicGenerator.demo932
open scoped SimpleC.SL.SAC

variable {Arch : SimpleC.SL.CArch.CArchSig}
variable {Endian : SimpleC.SL.CArch.CEndianSig}
variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : SimpleC.SL.StoreAux.StoreLibSig Arch Endian CRules DePredSig}

theorem full_to_seg (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l) (seg EC x 0 n l) := by
  exact CRules.toContext.derivable1_refl _

theorem undef_full_to_undef_seg
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (undef_full EC x n) (undef_seg EC x 0 n) := by
  simp only [undef_full, undef_seg, indexed_undef_full, Int.sub_zero]
  exact CRules.toContext.derivable1_refl _

theorem full_shape_to_seg_shape
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (full_shape EC x n) (seg_shape EC x 0 n) := by
  simp only [full_shape, seg_shape, indexed_undef_full, Int.sub_zero]
  exact CRules.toContext.derivable1_refl _

theorem mixed_full_to_mixed_seg
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_full EC x n l) (mixed_seg EC x 0 n l) := by
  exact CRules.toContext.derivable1_refl _

theorem seg_to_mixed_seg (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l)
      (mixed_seg EC x lo hi (List.map Option.some l)) := by
  induction l generalizing lo hi with
  | nil =>
      simp only [List.map]
      rel_rw [seg_empty EC x lo hi]
      rel_rw [mixed_seg_empty EC x lo hi]
      exact CRules.toContext.derivable1_refl _
  | cons a l ih =>
      simp only [List.map]
      rel_rw [seg_unfold EC x lo hi l a]
      rel_rw [mixed_seg_unfold EC x lo hi (List.map Option.some l) (some a)]
      simp only [mixed_at]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (CRules.toContext.derivable1_refl _) (ih (lo := lo + 1) (hi := hi))

theorem full_to_mixed_seg (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l)
      (mixed_seg EC x 0 n (List.map Option.some l)) :=
  CRules.toContext.derivable1_trans _ _ _
    (full_to_seg EC x n l) (seg_to_mixed_seg EC x 0 n l)

theorem mixed_seg_to_seg (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (mixed_seg EC x lo hi (List.map Option.some l))
      (seg EC x lo hi l) := by
  induction l generalizing lo hi with
  | nil =>
      simp only [List.map]
      rel_rw [mixed_seg_empty EC x lo hi]
      rel_rw [seg_empty EC x lo hi]
      exact CRules.toContext.derivable1_refl _
  | cons a l ih =>
      simp only [List.map]
      rel_rw [mixed_seg_unfold EC x lo hi (List.map Option.some l) (some a)]
      rel_rw [seg_unfold EC x lo hi l a]
      simp only [mixed_at]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (CRules.toContext.derivable1_refl _) (ih (lo := lo + 1) (hi := hi))

theorem missing_i_to_mixed_missing_i
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (missing_i EC x i lo hi l)
      (mixed_missing_i EC x i lo hi (List.map Option.some l)) := by
  letI : SacContext := ⟨CRules⟩
  induction l generalizing i lo hi with
  | nil =>
      simp only [List.map, missing_i, mixed_missing_i, indexed_missing_i]
      entailer!
  | cons a l ih =>
      simp only [List.map, missing_i, mixed_missing_i, indexed_missing_i, mixed_at]
      Split
      · Intros
        Left
        sep_apply (seg_to_mixed_seg EC x (lo + 1) hi l)
        entailer!
      · Intros
        Right
        apply split_pure_and_spatial_goals
        · exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
            (CRules.toContext.derivable1_refl _)
            (ih (i := i) (lo := lo + 1) (hi := hi))
        · apply dump_spatial_left
          assumption

theorem mixed_missing_i_to_missing_i
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) :
    CRules.derivable1
      (mixed_missing_i EC x i lo hi (List.map Option.some l))
      (missing_i EC x i lo hi l) := by
  letI : SacContext := ⟨CRules⟩
  induction l generalizing i lo hi with
  | nil =>
      simp only [List.map, mixed_missing_i, missing_i, indexed_missing_i]
      entailer!
  | cons a l ih =>
      simp only [List.map, mixed_missing_i, missing_i, indexed_missing_i, mixed_at]
      Split
      · Intros
        Left
        sep_apply (mixed_seg_to_seg EC x (lo + 1) hi l)
        entailer!
      · Intros
        Right
        apply split_pure_and_spatial_goals
        · exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
            (CRules.toContext.derivable1_refl _)
            (ih (i := i) (lo := lo + 1) (hi := hi))
        · apply dump_spatial_left
          assumption

private theorem undef_seg_to_mixed_seg_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (n : Nat) (hn : n = (hi - lo).toNat) :
    CRules.derivable1
      (indexed_undef_seg CRules (undef_at EC x) lo hi n)
      (indexed_seg CRules (mixed_at EC x) lo hi
        (List.replicate n none)) := by
  induction n generalizing lo with
  | zero =>
      simp only [indexed_undef_seg, List.replicate, indexed_seg]
      intro _ hs
      exact ⟨hs.1, hs.2⟩
  | succ n ih =>
      have htail : n = (hi - (lo + 1)).toNat := by omega
      simp only [indexed_undef_seg, List.replicate_succ, indexed_seg, mixed_at]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (CRules.toContext.derivable1_refl _)
        (ih (lo := lo + 1) htail)

theorem undef_seg_to_mixed_seg
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (undef_seg EC x lo hi)
      (mixed_seg EC x lo hi (List.replicate (hi - lo).toNat none)) := by
  simpa only [undef_seg, mixed_seg] using
    undef_seg_to_mixed_seg_rec EC x lo hi (hi - lo).toNat rfl

theorem undef_full_to_mixed_seg
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (undef_full EC x n)
      (mixed_seg EC x 0 n (List.replicate n.toNat none)) := by
  simpa only [Int.sub_zero] using
    CRules.toContext.derivable1_trans _ _ _
      (undef_full_to_undef_seg EC x n)
      (undef_seg_to_mixed_seg EC x 0 n)

theorem seg_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo mid hi : Int) (l : List EC.A) :
    CRules.logic_equiv (seg EC x (lo + mid) (lo + hi) l)
      (seg EC (x + lo * EC.sizeA) mid hi l) := by
  induction l generalizing lo mid hi with
  | nil =>
      simp only [seg, indexed_seg]
      constructor
      · intro _ hs
        have heq := hs.1
        refine ⟨?_, hs.2⟩
        change mid = hi
        change lo + mid = lo + hi at heq
        omega
      · intro _ hs
        have heq := hs.1
        refine ⟨?_, hs.2⟩
        change lo + mid = lo + hi
        change mid = hi at heq
        omega
  | cons a l ih =>
      simp only [seg, indexed_seg]
      rw [show lo + mid + 1 = lo + (mid + 1) by omega]
      have hstore : CRules.logic_equiv (at_ EC x (lo + mid) a)
          (at_ EC (x + lo * EC.sizeA) mid a) := by
        simpa only [Int.add_comm] using
          CRules.toContext.logic_equiv_symm _ _ (at_shift EC x lo mid a)
      exact CRules.toContext.logic_equiv_sepcon_proper.proper _ _ hstore _ _
        (ih (lo := lo) (mid := mid + 1) (hi := hi))

theorem mixed_seg_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo mid hi : Int) (l : List (Option EC.A)) :
    CRules.logic_equiv (mixed_seg EC x (lo + mid) (lo + hi) l)
      (mixed_seg EC (x + lo * EC.sizeA) mid hi l) := by
  induction l generalizing lo mid hi with
  | nil =>
      simp only [mixed_seg, indexed_seg]
      constructor
      · intro _ hs
        have heq := hs.1
        refine ⟨?_, hs.2⟩
        change mid = hi
        change lo + mid = lo + hi at heq
        omega
      · intro _ hs
        have heq := hs.1
        refine ⟨?_, hs.2⟩
        change lo + mid = lo + hi
        change mid = hi at heq
        omega
  | cons a l ih =>
      simp only [mixed_seg, indexed_seg]
      rw [show lo + mid + 1 = lo + (mid + 1) by omega]
      have hstore : CRules.logic_equiv (mixed_at EC x (lo + mid) a)
          (mixed_at EC (x + lo * EC.sizeA) mid a) := by
        simpa only [Int.add_comm] using
          CRules.toContext.logic_equiv_symm _ _
            (mixed_at_shift EC x lo mid a)
      exact CRules.toContext.logic_equiv_sepcon_proper.proper _ _ hstore _ _
        (ih (lo := lo) (mid := mid + 1) (hi := hi))

theorem seg_0_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.logic_equiv (seg EC x lo hi l)
      (seg EC (x + lo * EC.sizeA) 0 (hi - lo) l) := by
  have h := seg_shift EC x lo 0 (hi - lo) l
  rw [show lo + 0 = lo by omega, show lo + (hi - lo) = hi by omega] at h
  exact h

theorem mixed_seg_0_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.logic_equiv (mixed_seg EC x lo hi l)
      (mixed_seg EC (x + lo * EC.sizeA) 0 (hi - lo) l) := by
  have h := mixed_seg_shift EC x lo 0 (hi - lo) l
  rw [show lo + 0 = lo by omega, show lo + (hi - lo) = hi by omega] at h
  exact h

private theorem undef_seg_shift_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo mid hi : Int) (n : Nat) :
    CRules.logic_equiv
      (indexed_undef_seg CRules (undef_at EC x)
        (lo + mid) (lo + hi) n)
      (indexed_undef_seg CRules (undef_at EC (x + lo * EC.sizeA)) mid hi n) := by
  induction n generalizing mid with
  | zero =>
      simp only [indexed_undef_seg]
      constructor
      · intro _ hs
        have heq := hs.1
        refine ⟨?_, hs.2⟩
        change mid = hi
        change lo + mid = lo + hi at heq
        omega
      · intro _ hs
        have heq := hs.1
        refine ⟨?_, hs.2⟩
        change lo + mid = lo + hi
        change mid = hi at heq
        omega
  | succ n ih =>
      simp only [indexed_undef_seg]
      rw [show lo + mid + 1 = lo + (mid + 1) by omega]
      have hstore : CRules.logic_equiv (undef_at EC x (lo + mid))
          (undef_at EC (x + lo * EC.sizeA) mid) := by
        simpa only [Int.add_comm] using
          CRules.toContext.logic_equiv_symm _ _
            (undef_at_shift EC x lo mid)
      exact CRules.toContext.logic_equiv_sepcon_proper.proper _ _ hstore _ _
        (ih (mid := mid + 1))

theorem undef_seg_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo mid hi : Int) :
    CRules.logic_equiv (undef_seg EC x (lo + mid) (lo + hi))
      (undef_seg EC (x + lo * EC.sizeA) mid hi) := by
  have hcount : (lo + hi - (lo + mid)).toNat = (hi - mid).toNat := by
    congr 1
    omega
  simp only [undef_seg, hcount]
  exact undef_seg_shift_rec EC x lo mid hi (hi - mid).toNat

theorem undef_seg_0_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) :
    CRules.logic_equiv (undef_seg EC x lo hi)
      (undef_seg EC (x + lo * EC.sizeA) 0 (hi - lo)) := by
  have h := undef_seg_shift EC x lo 0 (hi - lo)
  rw [show lo + 0 = lo by omega, show lo + (hi - lo) = hi by omega] at h
  exact h

private theorem seg_shape_shift_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo mid hi : Int) (n : Nat) :
    CRules.logic_equiv
      (indexed_undef_seg CRules
        (fun i => CRules.exp EC.A fun a => at_ EC x i a) (lo + mid) (lo + hi) n)
      (indexed_undef_seg CRules
        (fun i => CRules.exp EC.A fun a => at_ EC (x + lo * EC.sizeA) i a)
        mid hi n) := by
  induction n generalizing mid with
  | zero =>
      simp only [indexed_undef_seg]
      constructor
      · intro _ hs
        have heq := hs.1
        refine ⟨?_, hs.2⟩
        change mid = hi
        change lo + mid = lo + hi at heq
        omega
      · intro _ hs
        have heq := hs.1
        refine ⟨?_, hs.2⟩
        change lo + mid = lo + hi
        change mid = hi at heq
        omega
  | succ n ih =>
      simp only [indexed_undef_seg]
      rw [show lo + mid + 1 = lo + (mid + 1) by omega]
      have hstore : CRules.logic_equiv
          (CRules.exp EC.A fun a => at_ EC x (lo + mid) a)
          (CRules.exp EC.A fun a => at_ EC (x + lo * EC.sizeA) mid a) := by
        apply Automation.logic_equiv_exp_rule
        intro a
        simpa only [Int.add_comm] using
          CRules.toContext.logic_equiv_symm _ _ (at_shift EC x lo mid a)
      exact CRules.toContext.logic_equiv_sepcon_proper.proper _ _ hstore _ _
        (ih (mid := mid + 1))

theorem seg_shape_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo mid hi : Int) :
    CRules.logic_equiv (seg_shape EC x (lo + mid) (lo + hi))
      (seg_shape EC (x + lo * EC.sizeA) mid hi) := by
  have hcount : (lo + hi - (lo + mid)).toNat = (hi - mid).toNat := by
    congr 1
    omega
  simp only [seg_shape, hcount]
  exact seg_shape_shift_rec EC x lo mid hi (hi - mid).toNat

theorem seg_shape_0_shift (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) :
    CRules.logic_equiv (seg_shape EC x lo hi)
      (seg_shape EC (x + lo * EC.sizeA) 0 (hi - lo)) := by
  have h := seg_shape_shift EC x lo 0 (hi - lo)
  rw [show lo + 0 = lo by omega, show lo + (hi - lo) = hi by omega] at h
  exact h

theorem seg_to_full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l)
      (full EC (x + lo * EC.sizeA) (hi - lo) l) := by
  simpa only [seg, full, indexed_full] using (seg_0_shift EC x lo hi l).left

theorem mixed_seg_to_mixed_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo hi l)
      (mixed_full EC (x + lo * EC.sizeA) (hi - lo) l) := by
  simpa only [mixed_seg, mixed_full, indexed_full] using
    (mixed_seg_0_shift EC x lo hi l).left

theorem mixed_full_to_full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (mixed_full EC x n (List.map Option.some l))
      (full EC x n l) :=
  CRules.toContext.derivable1_trans _ _ _
    (mixed_full_to_mixed_seg EC x n (List.map Option.some l))
    (mixed_seg_to_seg EC x 0 n l)

theorem full_to_mixed_full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l)
      (mixed_full EC x n (List.map Option.some l)) := by
  have h := CRules.toContext.derivable1_trans _ _ _
    (full_to_mixed_seg EC x n l)
    (mixed_seg_to_mixed_full EC x 0 n (List.map Option.some l))
  simpa only [Int.zero_mul, Int.add_zero, Int.sub_zero] using h

theorem undef_full_to_mixed_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (undef_full EC x n)
      (mixed_full EC x n (List.replicate n.toNat none)) := by
  have h := CRules.toContext.derivable1_trans _ _ _
    (undef_full_to_mixed_seg EC x n)
    (mixed_seg_to_mixed_full EC x 0 n (List.replicate n.toNat none))
  simpa only [Int.zero_mul, Int.add_zero, Int.sub_zero] using h

private theorem seg_to_undef_seg_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A)
    (hlen : Zlength l = hi - lo) :
    CRules.derivable1 (seg EC x lo hi l) (undef_seg EC x lo hi) := by
  induction l generalizing lo with
  | nil =>
      have hzero : (hi - lo).toNat = 0 := by
        rw [← hlen]
        simp
      simp only [seg, indexed_seg, undef_seg, hzero, indexed_undef_seg]
      intro _ hs
      exact ⟨hs.1, hs.2⟩
  | cons a l ih =>
      have hcount : (hi - lo).toNat = Nat.succ l.length := by
        rw [← hlen]
        simp [Zlength]
      have htail : Zlength l = hi - (lo + 1) := by
        simp only [Zlength_cons] at hlen
        omega
      have htailCount : (hi - (lo + 1)).toNat = l.length := by
        rw [← htail]
        simp [Zlength]
      have ihTail : CRules.derivable1
          (indexed_seg CRules (at_ EC x) (lo + 1) hi l)
          (indexed_undef_seg CRules (undef_at EC x) (lo + 1) hi l.length) := by
        simpa only [seg, undef_seg, htailCount] using ih (lo := lo + 1) htail
      simp only [seg, indexed_seg, undef_seg, hcount, indexed_undef_seg]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (EC.cell_to_undef (index_addr EC x lo) a) ihTail

theorem seg_to_undef_seg (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l) (undef_seg EC x lo hi) := by
  intro state hs
  have hlen := seg_Zlength EC x lo hi l state hs
  change Zlength l = hi - lo at hlen
  exact seg_to_undef_seg_rec EC x lo hi l hlen state hs

private theorem mixed_seg_to_undef_seg_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A))
    (hlen : Zlength l = hi - lo) :
    CRules.derivable1 (mixed_seg EC x lo hi l) (undef_seg EC x lo hi) := by
  induction l generalizing lo with
  | nil =>
      have hzero : (hi - lo).toNat = 0 := by
        rw [← hlen]
        simp
      simp only [mixed_seg, indexed_seg, undef_seg, hzero, indexed_undef_seg]
      intro _ hs
      exact ⟨hs.1, hs.2⟩
  | cons a l ih =>
      have hcount : (hi - lo).toNat = Nat.succ l.length := by
        rw [← hlen]
        simp [Zlength]
      have htail : Zlength l = hi - (lo + 1) := by
        simp only [Zlength_cons] at hlen
        omega
      have htailCount : (hi - (lo + 1)).toNat = l.length := by
        rw [← htail]
        simp [Zlength]
      have ihTail : CRules.derivable1
          (indexed_seg CRules (mixed_at EC x) (lo + 1) hi l)
          (indexed_undef_seg CRules (undef_at EC x) (lo + 1) hi l.length) := by
        simpa only [mixed_seg, undef_seg, htailCount] using ih (lo := lo + 1) htail
      simp only [mixed_seg, indexed_seg, undef_seg, hcount, indexed_undef_seg]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (mixed_at_to_undef_at EC x lo a) ihTail

theorem mixed_seg_to_undef_seg
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo hi l) (undef_seg EC x lo hi) := by
  intro state hs
  have hlen := mixed_seg_Zlength EC x lo hi l state hs
  change Zlength l = hi - lo at hlen
  exact mixed_seg_to_undef_seg_rec EC x lo hi l hlen state hs

private theorem seg_to_seg_shape_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A)
    (hlen : Zlength l = hi - lo) :
    CRules.derivable1 (seg EC x lo hi l) (seg_shape EC x lo hi) := by
  induction l generalizing lo with
  | nil =>
      have hzero : (hi - lo).toNat = 0 := by
        rw [← hlen]
        simp
      simp only [seg, indexed_seg, seg_shape, hzero, indexed_undef_seg]
      intro _ hs
      exact ⟨hs.1, hs.2⟩
  | cons a l ih =>
      have hcount : (hi - lo).toNat = Nat.succ l.length := by
        rw [← hlen]
        simp [Zlength]
      have htail : Zlength l = hi - (lo + 1) := by
        simp only [Zlength_cons] at hlen
        omega
      have htailCount : (hi - (lo + 1)).toNat = l.length := by
        rw [← htail]
        simp [Zlength]
      have ihTail : CRules.derivable1
          (indexed_seg CRules (at_ EC x) (lo + 1) hi l)
          (indexed_undef_seg CRules
            (fun i => CRules.exp EC.A fun a => at_ EC x i a) (lo + 1) hi l.length) := by
        simpa only [seg, seg_shape, htailCount] using ih (lo := lo + 1) htail
      simp only [seg, indexed_seg, seg_shape, hcount, indexed_undef_seg]
      exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
        (Automation.exp_right_rule a (CRules.toContext.derivable1_refl _))
        ihTail

theorem seg_to_seg_shape (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (seg EC x lo hi l) (seg_shape EC x lo hi) := by
  intro state hs
  have hlen := seg_Zlength EC x lo hi l state hs
  change Zlength l = hi - lo at hlen
  exact seg_to_seg_shape_rec EC x lo hi l hlen state hs

private theorem indexed_shape_to_values {A : Type}
    (P : Int → A → CRules.expr) (lo hi : Int) (n : Nat) :
    CRules.derivable1
      (indexed_undef_seg CRules (fun i => CRules.exp A (P i)) lo hi n)
      (CRules.exp (List A) fun l =>
        CRules.andp (CRules.coq_prop (Zlength l = hi - lo))
          (indexed_seg CRules P lo hi l)) := by
  induction n generalizing lo with
  | zero =>
      intro state hs
      refine ⟨[], ?_, hs⟩
      have heq := hs.1
      change lo = hi at heq
      change Zlength ([] : List A) = hi - lo
      simp only [Zlength_nil]
      omega
  | succ n ih =>
      intro state hs
      rcases hs with ⟨left, right, hj, ⟨a, ha⟩, ht⟩
      rcases ih (lo + 1) right ht with ⟨l, hlen, hseg⟩
      refine ⟨a :: l, ?_, left, right, hj, ha, hseg⟩
      change Zlength (a :: l) = hi - lo
      change Zlength l = hi - (lo + 1) at hlen
      rw [Zlength_cons]
      omega

theorem seg_shape_to_seg
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (seg_shape EC x lo hi)
      (CRules.exp (List EC.A) fun l =>
        CRules.andp (CRules.coq_prop (Zlength l = hi - lo)) (seg EC x lo hi l)) :=
  indexed_shape_to_values (at_ EC x) lo hi (hi - lo).toNat

theorem full_shape_to_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x n : Int) :
    CRules.derivable1 (full_shape EC x n)
      (CRules.exp (List EC.A) fun l =>
        CRules.andp (CRules.coq_prop (Zlength l = n)) (full EC x n l)) := by
  simpa only [full_shape, indexed_undef_full, seg_shape, full, Int.sub_zero] using
    seg_shape_to_seg EC x 0 n

theorem undef_seg_to_undef_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (undef_seg EC x lo hi)
      (undef_full EC (x + lo * EC.sizeA) (hi - lo)) := by
  simpa only [undef_seg, undef_full, indexed_undef_full, Int.sub_zero] using
    (undef_seg_0_shift EC x lo hi).left

theorem seg_shape_to_full_shape
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x lo hi : Int) :
    CRules.derivable1 (seg_shape EC x lo hi)
      (full_shape EC (x + lo * EC.sizeA) (hi - lo)) := by
  simpa only [seg_shape, full_shape, indexed_undef_full, Int.sub_zero] using
    (seg_shape_0_shift EC x lo hi).left

theorem missing_i_to_seg_head
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (a : EC.A) (l : List EC.A) :
    CRules.derivable1 (missing_i EC x lo lo hi (a :: l))
      (seg EC x (lo + 1) hi l) := by
  simp only [missing_i, indexed_missing_i]
  intro _ hs
  rcases hs with hs | hs
  · exact hs.2
  · have hfalse := hs.1
    change lo > lo at hfalse
    omega

theorem mixed_missing_i_to_mixed_seg_head
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (a : Option EC.A) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_missing_i EC x lo lo hi (a :: l))
      (mixed_seg EC x (lo + 1) hi l) := by
  simp only [mixed_missing_i, indexed_missing_i]
  intro _ hs
  rcases hs with hs | hs
  · exact hs.2
  · have hfalse := hs.1
    change lo > lo at hfalse
    omega

theorem undef_missing_i_to_undef_seg_head
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (h : lo < hi) :
    CRules.derivable1 (undef_missing_i EC x lo lo hi)
      (undef_seg EC x (lo + 1) hi) := by
  have hcount : (hi - lo).toNat = Nat.succ (hi - (lo + 1)).toNat := by omega
  simp only [undef_missing_i, hcount, indexed_undef_missing_i]
  intro _ hs
  rcases hs with hs | hs
  · exact hs.2
  · have hfalse := hs.1
    change lo > lo at hfalse
    omega

theorem missing_i_shape_to_seg_shape_head
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (h : lo < hi) :
    CRules.derivable1 (missing_i_shape EC x lo lo hi)
      (seg_shape EC x (lo + 1) hi) := by
  have hcount : (hi - lo).toNat = Nat.succ (hi - (lo + 1)).toNat := by omega
  simp only [missing_i_shape, hcount, indexed_undef_missing_i]
  intro _ hs
  rcases hs with hs | hs
  · exact hs.2
  · have hfalse := hs.1
    change lo > lo at hfalse
    omega

private theorem missing_i_to_undef_missing_i_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) (hlen : Zlength l = hi - lo) :
    CRules.derivable1 (missing_i EC x i lo hi l)
      (undef_missing_i EC x i lo hi) := by
  induction l generalizing lo with
  | nil =>
      have hzero : (hi - lo).toNat = 0 := by
        rw [← hlen]
        simp
      simp only [missing_i, undef_missing_i, indexed_missing_i, hzero, indexed_undef_missing_i]
      exact CRules.toContext.derivable1_refl _
  | cons a l ih =>
      have hcount : (hi - lo).toNat = Nat.succ l.length := by
        rw [← hlen]
        simp [Zlength]
      have htail : Zlength l = hi - (lo + 1) := by
        simp only [Zlength_cons] at hlen
        omega
      have htailCount : (hi - (lo + 1)).toNat = l.length := by
        rw [← htail]
        simp [Zlength]
      have hleft : CRules.derivable1
          (indexed_seg CRules (at_ EC x) (lo + 1) hi l)
          (indexed_undef_seg CRules (undef_at EC x) (lo + 1) hi l.length) := by
        simpa only [seg, undef_seg, htailCount] using
          seg_to_undef_seg_rec EC x (lo + 1) hi l htail
      have hright : CRules.derivable1
          (CRules.sepcon (at_ EC x lo a)
            (indexed_missing_i CRules (at_ EC x) i (lo + 1) hi l))
          (CRules.sepcon (undef_at EC x lo)
            (indexed_undef_missing_i CRules (undef_at EC x) i (lo + 1) hi l.length)) := by
        have ihTail : CRules.derivable1
            (indexed_missing_i CRules (at_ EC x) i (lo + 1) hi l)
            (indexed_undef_missing_i CRules (undef_at EC x) i (lo + 1) hi l.length) := by
          simpa only [missing_i, undef_missing_i, htailCount] using
            ih (lo := lo + 1) htail
        exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (EC.cell_to_undef (index_addr EC x lo) a) ihTail
      simp only [missing_i, undef_missing_i, indexed_missing_i, hcount, indexed_undef_missing_i]
      intro state hs
      rcases hs with hs | hs
      · exact Or.inl ⟨hs.1, hleft state hs.2⟩
      · exact Or.inr ⟨hs.1, hright state hs.2⟩

theorem missing_i_to_undef_missing_i
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (missing_i EC x i lo hi l)
      (undef_missing_i EC x i lo hi) := by
  intro state hs
  have hlen := missing_i_Zlength EC x i lo hi l state hs
  change Zlength l = hi - lo at hlen
  exact missing_i_to_undef_missing_i_rec EC x i lo hi l hlen state hs

private theorem mixed_missing_i_to_undef_missing_i_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List (Option EC.A))
    (hlen : Zlength l = hi - lo) :
    CRules.derivable1 (mixed_missing_i EC x i lo hi l)
      (undef_missing_i EC x i lo hi) := by
  induction l generalizing lo with
  | nil =>
      have hzero : (hi - lo).toNat = 0 := by
        rw [← hlen]
        simp
      simp only [mixed_missing_i, undef_missing_i, indexed_missing_i, hzero, indexed_undef_missing_i]
      exact CRules.toContext.derivable1_refl _
  | cons a l ih =>
      have hcount : (hi - lo).toNat = Nat.succ l.length := by
        rw [← hlen]
        simp [Zlength]
      have htail : Zlength l = hi - (lo + 1) := by
        simp only [Zlength_cons] at hlen
        omega
      have htailCount : (hi - (lo + 1)).toNat = l.length := by
        rw [← htail]
        simp [Zlength]
      have hleft : CRules.derivable1
          (indexed_seg CRules (mixed_at EC x) (lo + 1) hi l)
          (indexed_undef_seg CRules (undef_at EC x) (lo + 1) hi l.length) := by
        simpa only [mixed_seg, undef_seg, htailCount] using
          mixed_seg_to_undef_seg_rec EC x (lo + 1) hi l htail
      have hright : CRules.derivable1
          (CRules.sepcon (mixed_at EC x lo a)
            (indexed_missing_i CRules (mixed_at EC x) i (lo + 1) hi l))
          (CRules.sepcon (undef_at EC x lo)
            (indexed_undef_missing_i CRules (undef_at EC x) i (lo + 1) hi l.length)) := by
        have ihTail : CRules.derivable1
            (indexed_missing_i CRules (mixed_at EC x) i (lo + 1) hi l)
            (indexed_undef_missing_i CRules (undef_at EC x) i (lo + 1) hi l.length) := by
          simpa only [mixed_missing_i, undef_missing_i, htailCount] using
            ih (lo := lo + 1) htail
        exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (mixed_at_to_undef_at EC x lo a) ihTail
      simp only [mixed_missing_i, undef_missing_i, indexed_missing_i, hcount, indexed_undef_missing_i]
      intro state hs
      rcases hs with hs | hs
      · exact Or.inl ⟨hs.1, hleft state hs.2⟩
      · exact Or.inr ⟨hs.1, hright state hs.2⟩

theorem mixed_missing_i_to_undef_missing_i
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_missing_i EC x i lo hi l)
      (undef_missing_i EC x i lo hi) := by
  intro state hs
  have hlen := mixed_missing_i_Zlength EC x i lo hi l state hs
  change Zlength l = hi - lo at hlen
  exact mixed_missing_i_to_undef_missing_i_rec EC x i lo hi l hlen state hs

private theorem undef_missing_i_to_mixed_missing_i_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (n : Nat) (hn : n = (hi - lo).toNat) :
    CRules.derivable1
      (indexed_undef_missing_i CRules (undef_at EC x) i lo hi n)
      (indexed_missing_i CRules (mixed_at EC x) i lo hi
        (List.replicate n none)) := by
  induction n generalizing lo with
  | zero =>
      simp only [indexed_undef_missing_i, List.replicate, indexed_missing_i]
      exact CRules.toContext.derivable1_refl _
  | succ n ih =>
      have htail : n = (hi - (lo + 1)).toNat := by omega
      have hleft := undef_seg_to_mixed_seg_rec EC x (lo + 1) hi n htail
      have hright : CRules.derivable1
          (CRules.sepcon (undef_at EC x lo)
            (indexed_undef_missing_i CRules (undef_at EC x) i (lo + 1) hi n))
          (CRules.sepcon (mixed_at EC x lo none)
            (indexed_missing_i CRules (mixed_at EC x) i (lo + 1) hi (List.replicate n none))) :=
        CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _) (ih (lo := lo + 1) htail)
      simp only [indexed_undef_missing_i, List.replicate_succ, indexed_missing_i, mixed_at]
      intro state hs
      rcases hs with hs | hs
      · exact Or.inl ⟨hs.1, hleft state hs.2⟩
      · exact Or.inr ⟨hs.1, hright state hs.2⟩

theorem undef_missing_i_to_mixed_missing_i
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) (x i lo hi : Int) :
    CRules.derivable1 (undef_missing_i EC x i lo hi)
      (mixed_missing_i EC x i lo hi
        (List.replicate (hi - lo).toNat none)) := by
  simpa only [undef_missing_i, mixed_missing_i] using
    undef_missing_i_to_mixed_missing_i_rec EC x i lo hi (hi - lo).toNat rfl

private theorem missing_i_to_missing_i_shape_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) (hlen : Zlength l = hi - lo) :
    CRules.derivable1 (missing_i EC x i lo hi l)
      (missing_i_shape EC x i lo hi) := by
  induction l generalizing lo with
  | nil =>
      have hzero : (hi - lo).toNat = 0 := by
        rw [← hlen]
        simp
      simp only [missing_i, missing_i_shape, indexed_missing_i, hzero, indexed_undef_missing_i]
      exact CRules.toContext.derivable1_refl _
  | cons a l ih =>
      have hcount : (hi - lo).toNat = Nat.succ l.length := by
        rw [← hlen]
        simp [Zlength]
      have htail : Zlength l = hi - (lo + 1) := by
        simp only [Zlength_cons] at hlen
        omega
      have htailCount : (hi - (lo + 1)).toNat = l.length := by
        rw [← htail]
        simp [Zlength]
      have hleft : CRules.derivable1
          (indexed_seg CRules (at_ EC x) (lo + 1) hi l)
          (indexed_undef_seg CRules
            (fun i => CRules.exp EC.A fun a => at_ EC x i a) (lo + 1) hi l.length) := by
        simpa only [seg, seg_shape, htailCount] using
          seg_to_seg_shape_rec EC x (lo + 1) hi l htail
      have hright : CRules.derivable1
          (CRules.sepcon (at_ EC x lo a)
            (indexed_missing_i CRules (at_ EC x) i (lo + 1) hi l))
          (CRules.sepcon (CRules.exp EC.A fun a => at_ EC x lo a)
            (indexed_undef_missing_i CRules
              (fun i => CRules.exp EC.A fun a => at_ EC x i a) i (lo + 1) hi l.length)) := by
        have ihTail : CRules.derivable1
            (indexed_missing_i CRules (at_ EC x) i (lo + 1) hi l)
            (indexed_undef_missing_i CRules
              (fun i => CRules.exp EC.A fun a => at_ EC x i a) i (lo + 1) hi l.length) := by
          simpa only [missing_i, missing_i_shape, htailCount] using
            ih (lo := lo + 1) htail
        exact CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (Automation.exp_right_rule a (CRules.toContext.derivable1_refl _)) ihTail
      simp only [missing_i, missing_i_shape, indexed_missing_i, hcount, indexed_undef_missing_i]
      intro state hs
      rcases hs with hs | hs
      · exact Or.inl ⟨hs.1, hleft state hs.2⟩
      · exact Or.inr ⟨hs.1, hright state hs.2⟩

theorem missing_i_to_missing_i_shape
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x i lo hi : Int) (l : List EC.A) :
    CRules.derivable1 (missing_i EC x i lo hi l)
      (missing_i_shape EC x i lo hi) := by
  intro state hs
  have hlen := missing_i_Zlength EC x i lo hi l state hs
  change Zlength l = hi - lo at hlen
  exact missing_i_to_missing_i_shape_rec EC x i lo hi l hlen state hs

theorem full_to_undef_full (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l) (undef_full EC x n) := by
  have h := CRules.toContext.derivable1_trans _ _ _ (full_to_seg EC x n l) <|
    CRules.toContext.derivable1_trans _ _ _ (seg_to_undef_seg EC x 0 n l)
      (undef_seg_to_undef_full EC x 0 n)
  simpa only [Int.zero_mul, Int.add_zero, Int.sub_zero] using h

theorem mixed_seg_to_undef_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_seg EC x lo hi l)
      (undef_full EC (x + lo * EC.sizeA) (hi - lo)) :=
  CRules.toContext.derivable1_trans _ _ _
    (mixed_seg_to_undef_seg EC x lo hi l) (undef_seg_to_undef_full EC x lo hi)

theorem mixed_full_to_undef_seg
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_full EC x n l) (undef_seg EC x 0 n) :=
  CRules.toContext.derivable1_trans _ _ _
    (mixed_full_to_mixed_seg EC x n l) (mixed_seg_to_undef_seg EC x 0 n l)

theorem mixed_full_to_undef_full
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_full EC x n l) (undef_full EC x n) := by
  have h := CRules.toContext.derivable1_trans _ _ _
    (mixed_full_to_undef_seg EC x n l) (undef_seg_to_undef_full EC x 0 n)
  simpa only [Int.zero_mul, Int.add_zero, Int.sub_zero] using h

theorem full_to_full_shape (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x n : Int) (l : List EC.A) :
    CRules.derivable1 (full EC x n l) (full_shape EC x n) := by
  have h := CRules.toContext.derivable1_trans _ _ _ (full_to_seg EC x n l) <|
    CRules.toContext.derivable1_trans _ _ _ (seg_to_seg_shape EC x 0 n l)
      (seg_shape_to_full_shape EC x 0 n)
  simpa only [Int.zero_mul, Int.add_zero, Int.sub_zero] using h

private theorem sepcon_coq_false_elim (CRules : SeparationLogicSig)
    (P Q : CRules.expr) :
    CRules.derivable1 (CRules.sepcon P (CRules.coq_prop False)) Q := by
  intro _ hs
  rcases hs with ⟨_, _, _, _, hfalse⟩
  change False at hfalse
  exact False.elim hfalse

theorem missing_i_to_seg_tail
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (a : EC.A) (l : List EC.A) :
    CRules.derivable1 (missing_i EC x (hi - 1) lo hi (l ++ [a]))
      (seg EC x lo (hi - 1) l) := by
  induction l generalizing lo with
  | nil =>
      simp only [List.nil_append, missing_i, indexed_missing_i]
      intro state hs
      rcases hs with hs | hs
      · exact ⟨hs.1.symm, hs.2.2⟩
      · exact sepcon_coq_false_elim CRules (at_ EC x lo a)
          (seg EC x lo (hi - 1) []) state hs.2
  | cons b l ih =>
      simp only [List.cons_append, missing_i, indexed_missing_i, seg, indexed_seg]
      intro state hs
      rcases hs with hs | hs
      · have heq := hs.1
        change hi - 1 = lo at heq
        have hlen := seg_Zlength EC x (lo + 1) hi (l ++ [a]) state hs.2
        change Zlength (l ++ [a]) = hi - (lo + 1) at hlen
        simp [Zlength] at hlen
        omega
      · exact (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _)
          (ih (lo := lo + 1))) state hs.2

theorem mixed_missing_i_to_mixed_seg_tail
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (a : Option EC.A) (l : List (Option EC.A)) :
    CRules.derivable1 (mixed_missing_i EC x (hi - 1) lo hi (l ++ [a]))
      (mixed_seg EC x lo (hi - 1) l) := by
  induction l generalizing lo with
  | nil =>
      simp only [List.nil_append, mixed_missing_i, indexed_missing_i]
      intro state hs
      rcases hs with hs | hs
      · exact ⟨hs.1.symm, hs.2.2⟩
      · exact sepcon_coq_false_elim CRules (mixed_at EC x lo a)
          (mixed_seg EC x lo (hi - 1) []) state hs.2
  | cons b l ih =>
      simp only [List.cons_append, mixed_missing_i, indexed_missing_i, mixed_seg, indexed_seg]
      intro state hs
      rcases hs with hs | hs
      · have heq := hs.1
        change hi - 1 = lo at heq
        have hlen := mixed_seg_Zlength EC x (lo + 1) hi (l ++ [a]) state hs.2
        change Zlength (l ++ [a]) = hi - (lo + 1) at hlen
        simp [Zlength] at hlen
        omega
      · exact (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _)
          (ih (lo := lo + 1))) state hs.2

private theorem undef_missing_i_to_undef_seg_tail_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (n : Nat) (hlt : lo < hi)
    (hn : n = (hi - (lo + 1)).toNat) :
    CRules.derivable1
      (indexed_undef_missing_i CRules (undef_at EC x) (hi - 1) lo hi (Nat.succ n))
      (indexed_undef_seg CRules (undef_at EC x) lo (hi - 1) n) := by
  induction n generalizing lo with
  | zero =>
      simp only [indexed_undef_missing_i, indexed_undef_seg]
      intro state hs
      rcases hs with hs | hs
      · constructor
        · change lo = hi - 1
          have heq := hs.1
          change hi - 1 = lo at heq
          exact heq.symm
        · exact hs.2.2
      · have hgt := hs.1
        change hi - 1 > lo at hgt
        omega
  | succ n ih =>
      have hltTail : lo + 1 < hi := by omega
      have hnTail : n = (hi - ((lo + 1) + 1)).toNat := by omega
      simp only [indexed_undef_missing_i, indexed_undef_seg]
      intro state hs
      rcases hs with hs | hs
      · have heq := hs.1
        change hi - 1 = lo at heq
        omega
      · exact (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _)
          (ih (lo := lo + 1) hltTail hnTail)) state hs.2

theorem undef_missing_i_to_undef_seg_tail
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (h : lo < hi) :
    CRules.derivable1 (undef_missing_i EC x (hi - 1) lo hi)
      (undef_seg EC x lo (hi - 1)) := by
  have hsource : (hi - lo).toNat = Nat.succ (hi - (lo + 1)).toNat := by omega
  have htarget : (hi - 1 - lo).toNat = (hi - (lo + 1)).toNat := by
    congr 1
    omega
  simp only [undef_missing_i, undef_seg, hsource, htarget]
  exact undef_missing_i_to_undef_seg_tail_rec EC x lo hi
    (hi - (lo + 1)).toNat h rfl

private theorem missing_i_shape_to_seg_shape_tail_rec
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (n : Nat) (hlt : lo < hi)
    (hn : n = (hi - (lo + 1)).toNat) :
    CRules.derivable1
      (indexed_undef_missing_i CRules
        (fun i => CRules.exp EC.A fun a => at_ EC x i a) (hi - 1) lo hi (Nat.succ n))
      (indexed_undef_seg CRules
        (fun i => CRules.exp EC.A fun a => at_ EC x i a) lo (hi - 1) n) := by
  induction n generalizing lo with
  | zero =>
      simp only [indexed_undef_missing_i, indexed_undef_seg]
      intro state hs
      rcases hs with hs | hs
      · exact ⟨hs.1.symm, hs.2.2⟩
      · have hgt := hs.1
        change hi - 1 > lo at hgt
        omega
  | succ n ih =>
      have hltTail : lo + 1 < hi := by omega
      have hnTail : n = (hi - ((lo + 1) + 1)).toNat := by omega
      simp only [indexed_undef_missing_i, indexed_undef_seg]
      intro state hs
      rcases hs with hs | hs
      · have heq := hs.1
        change hi - 1 = lo at heq
        omega
      · exact (CRules.toContext.derivable1_sepcon_mono _ _ _ _
          (CRules.toContext.derivable1_refl _)
          (ih (lo := lo + 1) hltTail hnTail)) state hs.2

theorem missing_i_shape_to_seg_shape_tail
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig)
    (x lo hi : Int) (h : lo < hi) :
    CRules.derivable1 (missing_i_shape EC x (hi - 1) lo hi)
      (seg_shape EC x lo (hi - 1)) := by
  have hsource : (hi - lo).toNat = Nat.succ (hi - (lo + 1)).toNat := by omega
  have htarget : (hi - 1 - lo).toNat = (hi - (lo + 1)).toNat := by
    congr 1
    omega
  simp only [missing_i_shape, seg_shape, hsource, htarget]
  exact missing_i_shape_to_seg_shape_tail_rec EC x lo hi
    (hi - (lo + 1)).toNat h rfl

end SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib
