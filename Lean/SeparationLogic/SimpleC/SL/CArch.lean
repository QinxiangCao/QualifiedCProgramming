import AUXLib.NiaCompat
import compcert.lib.Coqlib
import compcert.lib.Integers
import Init.Data.Vector.Extract
import Init.Data.Vector.InsertIdx
import Init.Data.Vector.Lemmas
import Lean.Elab.Tactic.Omega

namespace SimpleC.SL.CArch

open CompCert

structure CArchSig : Type where
  ptr_size : Nat
  ptr_align : Int
  addr_max_unsigned : Int
  ptr_size_pos : 0 < Int.ofNat ptr_size
  ptr_align_power_two : ∃ k : Nat, ptr_align = Z.pow 2 (Int.ofNat k)
  addr_max_unsigned_nonneg : 0 ≤ addr_max_unsigned
  addr_max_unsigned_fits_ptr : addr_max_unsigned < Z.pow 2 (8 * Int.ofNat ptr_size)

namespace CArchSig

theorem ptr_aligned_aligned_4 (self : CArchSig) (hdiv : (4 : Int) ∣ self.ptr_align)
    (x : Int) (h : Z.modulo x self.ptr_align = 0) : Z.modulo x 4 = 0 := by
  exact Int.fmod_eq_zero_of_dvd (Int.dvd_trans hdiv (Int.dvd_of_fmod_eq_zero h))

abbrev ptr_size_Z (self : CArchSig) : Int :=
  Int.ofNat self.ptr_size

def ptr_width_Z (self : CArchSig) : Int :=
  8 * self.ptr_size_Z

def aligned (_self : CArchSig) (align p : Int) : Prop :=
  Z.modulo p align = 0

def valid_addr_range (self : CArchSig) (p len : Int) : Prop :=
  0 ≤ p ∧ 0 ≤ len ∧ p + len - 1 ≤ self.addr_max_unsigned

def valid_object (self : CArchSig) (p len align : Int) : Prop :=
  self.valid_addr_range p len ∧ self.aligned align p

def valid_ptr_value (self : CArchSig) (v : Int) : Prop :=
  0 ≤ v ∧ v ≤ self.addr_max_unsigned

theorem ptr_align_pos (self : CArchSig) : 0 < self.ptr_align := by
  obtain ⟨k, hk⟩ := self.ptr_align_power_two
  rw [hk]
  exact Int.pow_pos (by decide)

theorem valid_ptr_value_range (self : CArchSig) (v : Int)
    (h : self.valid_ptr_value v) : 0 ≤ v ∧ v < Z.pow 2 self.ptr_width_Z :=
  ⟨h.1, Int.lt_of_le_of_lt h.2 self.addr_max_unsigned_fits_ptr⟩

theorem aligned_weaken (self : CArchSig) (a b p : Int)
    (_ha : 0 < a) (_hb : 0 < b) (hab : a ∣ b)
    (h : self.aligned b p) : self.aligned a p := by
  exact Int.fmod_eq_zero_of_dvd (Int.dvd_trans hab (Int.dvd_of_fmod_eq_zero h))

end CArchSig

namespace Arch32

abbrev ptr_size : Nat := 4
def ptr_align : Int := 4
def addr_max_unsigned : Int := Int.max_unsigned
def ptr_size_Z : Int := Int.ofNat ptr_size
def ptr_width_Z : Int := 8 * ptr_size_Z
def aligned (align p : Int) : Prop := Z.modulo p align = 0

theorem ptr_size_pos : 0 < ptr_size_Z := by decide

theorem ptr_size_32_or_64 : ptr_size = 4 ∨ ptr_size = 8 :=
  Or.inl rfl

theorem ptr_align_pos : 0 < ptr_align := by decide

theorem ptr_aligned_aligned_4 :
    ∀ x, aligned ptr_align x → Z.modulo x 4 = 0 := by
  intro x h
  exact h

theorem addr_max_unsigned_ge_7 : 7 ≤ addr_max_unsigned := by decide

theorem ptr_size_fits_addr : ptr_size_Z - 1 ≤ addr_max_unsigned := by
  decide

theorem int_max_fits_addr : Int.max_unsigned ≤ addr_max_unsigned := by
  exact Int.le_refl _

def valid_addr_range (p len : Int) : Prop :=
  0 ≤ p ∧ 0 ≤ len ∧ p + len - 1 ≤ addr_max_unsigned

def valid_object (p len align : Int) : Prop :=
  valid_addr_range p len ∧ aligned align p

def valid_ptr_value (v : Int) : Prop :=
  0 ≤ v ∧ v ≤ addr_max_unsigned

end Arch32

abbrev Arch32 : CArchSig where
  ptr_size := Arch32.ptr_size
  ptr_align := Arch32.ptr_align
  addr_max_unsigned := Arch32.addr_max_unsigned
  ptr_size_pos := Arch32.ptr_size_pos
  ptr_align_power_two := ⟨2, by decide⟩
  addr_max_unsigned_nonneg := by decide
  addr_max_unsigned_fits_ptr := by decide

namespace Arch64

abbrev ptr_size : Nat := 8
def ptr_align : Int := 8
def addr_max_unsigned : Int := Int64.max_unsigned
def ptr_size_Z : Int := Int.ofNat ptr_size
def ptr_width_Z : Int := 8 * ptr_size_Z
def aligned (align p : Int) : Prop := Z.modulo p align = 0

theorem ptr_size_pos : 0 < ptr_size_Z := by decide

theorem ptr_size_32_or_64 : ptr_size = 4 ∨ ptr_size = 8 :=
  Or.inr rfl

theorem ptr_align_pos : 0 < ptr_align := by decide

theorem ptr_aligned_aligned_4 :
    ∀ x, aligned ptr_align x → Z.modulo x 4 = 0 := by
  intro x h
  unfold aligned ptr_align at h
  unfold Z.modulo at h ⊢
  apply Int.fmod_eq_zero_of_dvd
  exact Int.dvd_trans (show (4 : Int) ∣ 8 by decide) (Int.dvd_of_fmod_eq_zero h)

theorem addr_max_unsigned_ge_7 : 7 ≤ addr_max_unsigned := by decide

theorem ptr_size_fits_addr : ptr_size_Z - 1 ≤ addr_max_unsigned := by
  decide

theorem int_max_fits_addr : Int.max_unsigned ≤ addr_max_unsigned := by
  decide

def valid_addr_range (p len : Int) : Prop :=
  0 ≤ p ∧ 0 ≤ len ∧ p + len - 1 ≤ addr_max_unsigned

def valid_object (p len align : Int) : Prop :=
  valid_addr_range p len ∧ aligned align p

def valid_ptr_value (v : Int) : Prop :=
  0 ≤ v ∧ v ≤ addr_max_unsigned

end Arch64

abbrev Arch64 : CArchSig where
  ptr_size := Arch64.ptr_size
  ptr_align := Arch64.ptr_align
  addr_max_unsigned := Arch64.addr_max_unsigned
  ptr_size_pos := Arch64.ptr_size_pos
  ptr_align_power_two := ⟨3, by decide⟩
  addr_max_unsigned_nonneg := by decide
  addr_max_unsigned_fits_ptr := by decide

def vector_cons {α : Type} {n : Nat}
    (x : α) (xs : Vector α n) : Vector α (n + 1) :=
  (#v[x] ++ xs).cast (by omega)

def vector_head {α : Type} {n : Nat} (xs : Vector α (n + 1)) : α :=
  xs[0]

def vector_tail {α : Type} {n : Nat}
    (xs : Vector α (n + 1)) : Vector α n :=
  Vector.ofFn fun i => xs[i.val + 1]

theorem vector_head_cons {α : Type} {n : Nat}
    (x : α) (xs : Vector α n) : vector_head (vector_cons x xs) = x := by
  simp only [vector_head, vector_cons, Vector.getElem_cast]
  rw [Vector.getElem_append_left (hi := by omega)]
  rfl

theorem vector_tail_cons {α : Type} {n : Nat}
    (x : α) (xs : Vector α n) : vector_tail (vector_cons x xs) = xs := by
  apply Vector.ext
  intro i hi
  simp only [vector_cons, vector_tail, Vector.getElem_ofFn, Vector.getElem_cast]
  rw [Vector.getElem_append_right]
  · simp
  · omega

theorem vector_cons_eta {α : Type} {n : Nat} (xs : Vector α (n + 1)) :
    vector_cons (vector_head xs) (vector_tail xs) = xs := by
  apply Vector.ext
  intro i hi
  cases i with
  | zero =>
      simp only [vector_cons, vector_head, Vector.getElem_cast]
      rw [Vector.getElem_append_left (hi := by omega)]
      rfl
  | succ i =>
      simp only [vector_cons, vector_tail, Vector.getElem_cast]
      rw [Vector.getElem_append_right]
      · simp
      · omega

private theorem pow_bytes_succ (n : Nat) :
    Z.pow 2 (8 * Int.ofNat (n + 1)) =
      256 * Z.pow 2 (8 * Int.ofNat n) := by
  change (2 : Int) ^ (8 * (n + 1)) = 256 * (2 : Int) ^ (8 * n)
  rw [show 8 * (n + 1) = 8 + 8 * n by omega]
  rw [Int.pow_add]
  rw [show (2 : Int) ^ 8 = 256 by decide]

private theorem pow_bytes_pos (n : Nat) :
    0 < Z.pow 2 (8 * Int.ofNat n) := by
  change 0 < (2 : Int) ^ (8 * n)
  exact Int.pow_pos (by decide)

private theorem byte_eqm_iff_mod_eq (x y : Int) :
    Byte.eqm x y ↔ Z.modulo x 256 = Z.modulo y 256 := by
  constructor
  · exact Byte.eqm_mod_eq x y
  · intro h
    apply Byte.eqm_trans x (Z.modulo x 256) y
    · exact Zbits.eqmod_mod 256 x
    · apply Byte.eqm_trans (Z.modulo x 256) (Z.modulo y 256) y
      · exact Byte.eqm_refl2 _ _ h
      · exact Byte.eqm_sym y (Z.modulo y 256) (Zbits.eqmod_mod 256 y)


def byte_vector_eqm : (n : Nat) → Vector Int n → Vector Int n → Prop
  | 0, _, _ => True
  | n + 1, v1, v2 =>
      Byte.eqm (vector_head v1) (vector_head v2) ∧
        byte_vector_eqm n (vector_tail v1) (vector_tail v2)

structure CEndianSig : Type where
  n_bytes_to_Z : (n : Nat) → Vector Int n → Int
  Z_to_n_bytes : Int → (length : Nat) → Vector Int length
  eqm_bytes_to_Z_eq : ∀ n (v1 v2 : Vector Int n),
    byte_vector_eqm n v1 v2 → n_bytes_to_Z n v1 = n_bytes_to_Z n v2
  Z_to_n_bytes_to_Z : ∀ length v,
    n_bytes_to_Z length (Z_to_n_bytes v length) = Z.modulo v (Z.pow 2 (8 * Int.ofNat length))
  n_bytes_to_Z_single : ∀ x, n_bytes_to_Z 1 #v[x] = Z.modulo x (Z.pow 2 8)

namespace CEndianSig

def bytes_eqm (_self : CEndianSig) := byte_vector_eqm

def merge_n_bytes (self : CEndianSig) (n : Nat) (bytes : Vector Int n) (v : Int) : Prop :=
  Z.modulo v (Z.pow 2 (8 * Int.ofNat n)) = self.n_bytes_to_Z n bytes

theorem merge_n_bytes_eqm (self : CEndianSig) (n : Nat) (v1 v2 : Vector Int n) (x : Int)
    (h : self.bytes_eqm n v1 v2) (hm : self.merge_n_bytes n v1 x) :
    self.merge_n_bytes n v2 x := hm.trans (self.eqm_bytes_to_Z_eq n v1 v2 h)

theorem merge_n_bytes_value_eqm (self : CEndianSig) (n : Nat) (bytes : Vector Int n) (v v' : Int)
    (h : Z.modulo v (Z.pow 2 (8 * Int.ofNat n)) = Z.modulo v' (Z.pow 2 (8 * Int.ofNat n)))
    (hm : self.merge_n_bytes n bytes v) : self.merge_n_bytes n bytes v' := h.symm.trans hm

private def byte_vectors : (n : Nat) → List (Vector Int n)
  | 0 => [#v[]]
  | n + 1 => (List.range 256).flatMap fun b =>
      (byte_vectors n).map (vector_cons (Int.ofNat b))

private theorem byte_vectors_cover (n : Nat) (bytes : Vector Int n) :
    ∃ canon, canon ∈ byte_vectors n ∧ byte_vector_eqm n bytes canon := by
  induction n with
  | zero => exact ⟨#v[], by simp [byte_vectors], trivial⟩
  | succ n ih =>
    obtain ⟨canon, hc, he⟩ := ih (vector_tail bytes)
    let b := Z.modulo (vector_head bytes) 256
    have hb0 : 0 ≤ b := Int.fmod_nonneg_of_pos _ (by decide)
    have hb1 : b < 256 := Int.fmod_lt_of_pos _ (by decide)
    have hb : Int.ofNat b.toNat = b := Int.toNat_of_nonneg hb0
    refine ⟨vector_cons b canon, ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨b.toNat, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_map.mpr
      exact ⟨canon, hc, by rw [hb]⟩
    · simp only [byte_vector_eqm, vector_head_cons, vector_tail_cons]
      exact ⟨Zbits.eqmod_mod 256 _, he⟩

private theorem byte_vectors_length (n : Nat) :
    (byte_vectors n).length = (Z.pow 2 (8 * Int.ofNat n)).toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [byte_vectors, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.length_range, List.sum_replicate_nat, ih]
    rw [pow_bytes_succ, Int.toNat_mul (by decide) (Int.le_of_lt (pow_bytes_pos n))]
    rfl

-- Equal finite cardinality turns the round-trip coverage into a range bound.
private theorem reverse_subset {xs ys : List Int} (hd : xs.Nodup)
    (hl : ys.length ≤ xs.length) (hs : xs ⊆ ys) : ys ⊆ xs := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [hy]
  | cons a xs ih =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hd
    have hay : a ∈ ys := hs (by simp)
    have hlen := List.length_erase_of_mem hay
    have hsub : xs ⊆ ys.erase a := by
      intro x hx
      have hne : x ≠ a := by intro he; subst x; exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (hs (by simp [hx]))
    have hr := ih hd (ys := ys.erase a) (by simp only [List.length_cons] at hl; omega) hsub
    intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    · exact List.mem_cons.mpr (Or.inr (hr ((List.mem_erase_of_ne hxa).mpr hx)))

theorem n_bytes_to_Z_range (self : CEndianSig) (n : Nat) (bytes : Vector Int n) :
    0 ≤ self.n_bytes_to_Z n bytes ∧ self.n_bytes_to_Z n bytes < Z.pow 2 (8 * Int.ofNat n) := by
  let modulus := Z.pow 2 (8 * Int.ofNat n)
  have hp : 0 < modulus := pow_bytes_pos n
  let residues := (List.range modulus.toNat).map Int.ofNat
  let decoded := (byte_vectors n).map (self.n_bytes_to_Z n)
  have hcover : residues ⊆ decoded := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have hk := List.mem_range.mp hk
    obtain ⟨canon, hc, he⟩ := byte_vectors_cover n (self.Z_to_n_bytes (Int.ofNat k) n)
    apply List.mem_map.mpr
    refine ⟨canon, hc, ?_⟩
    rw [← self.eqm_bytes_to_Z_eq n _ _ he, self.Z_to_n_bytes_to_Z]
    apply Int.fmod_eq_of_lt
    · exact Int.ofNat_zero_le k
    · change (k : Int) < modulus
      omega
  have hdup : residues.Nodup := List.Pairwise.map Int.ofNat (by
    intro a b hab he
    exact hab (Int.ofNat_inj.mp he)) List.nodup_range
  have hlen : decoded.length ≤ residues.length := by
    simp only [decoded, residues, List.length_map, List.length_range, byte_vectors_length]
    exact Nat.le_refl _
  obtain ⟨canon, hc, he⟩ := byte_vectors_cover n bytes
  have hin : self.n_bytes_to_Z n bytes ∈ decoded :=
    List.mem_map.mpr ⟨canon, hc, (self.eqm_bytes_to_Z_eq n _ _ he).symm⟩
  have hr := reverse_subset hdup hlen hcover hin
  obtain ⟨k, hk, he⟩ := List.mem_map.mp hr
  have hk := List.mem_range.mp hk
  change (k : Int) = self.n_bytes_to_Z n bytes at he
  change 0 ≤ self.n_bytes_to_Z n bytes ∧ self.n_bytes_to_Z n bytes < modulus
  omega

theorem merge_n_bytes_self (self : CEndianSig) (n : Nat) (bytes : Vector Int n) :
    self.merge_n_bytes n bytes (self.n_bytes_to_Z n bytes) :=
  Int.fmod_eq_of_lt (self.n_bytes_to_Z_range n bytes).1 (self.n_bytes_to_Z_range n bytes).2

theorem merge_byte_equiv_merge_n_bytes (self : CEndianSig) (x y : Int) :
    Byte.eqm x y ↔ self.merge_n_bytes 1 #v[x] y := by
  unfold merge_n_bytes
  rw [self.n_bytes_to_Z_single, byte_eqm_iff_mod_eq]
  exact eq_comm

-- Compatibility names for clients being migrated to the generic byte interface.
-- These are definitions and consequences, never additional implementation laws.
def merge_short (self : CEndianSig) (a b v : Int) := self.merge_n_bytes 2 #v[a,b] v
def merge_int (self : CEndianSig) (a b c d v : Int) := self.merge_n_bytes 4 #v[a,b,c,d] v
def merge_int64 (self : CEndianSig) (a b c d e f g h v : Int) := self.merge_n_bytes 8 #v[a,b,c,d,e,f,g,h] v

theorem merge_short_equiv_merge_n_bytes (self : CEndianSig) (a b v : Int) :
    self.merge_short a b v ↔ self.merge_n_bytes 2 #v[a,b] v := Iff.rfl
theorem merge_int_equiv_merge_n_bytes (self : CEndianSig) (a b c d v : Int) :
    self.merge_int a b c d v ↔ self.merge_n_bytes 4 #v[a,b,c,d] v := Iff.rfl
theorem merge_int64_equiv_merge_n_bytes (self : CEndianSig) (a b c d e f g h v : Int) :
    self.merge_int64 a b c d e f g h v ↔ self.merge_n_bytes 8 #v[a,b,c,d,e,f,g,h] v := Iff.rfl

theorem merge_short_eqm (self : CEndianSig) (x1 x2 y1 y2 v : Int)
    (h1 : Byte.eqm x1 y1)
    (h2 : Byte.eqm x2 y2)
    (hm : self.merge_short x1 x2 v) : self.merge_short y1 y2 v := by
  apply self.merge_n_bytes_eqm 2 #v[x1,x2] _ v _ hm
  exact ⟨h1, h2, trivial⟩

theorem merge_short_value_eqm (self : CEndianSig) (x1 x2 v v' : Int)
    (h : Z.modulo v (Z.pow 2 16) = Z.modulo v' (Z.pow 2 16))
    (hm : self.merge_short x1 x2 v) : self.merge_short x1 x2 v' :=
  self.merge_n_bytes_value_eqm 2 _ v v' h hm

theorem merge_int_eqm (self : CEndianSig) (x1 x2 x3 x4 y1 y2 y3 y4 v : Int)
    (h1 : Byte.eqm x1 y1)
    (h2 : Byte.eqm x2 y2)
    (h3 : Byte.eqm x3 y3)
    (h4 : Byte.eqm x4 y4)
    (hm : self.merge_int x1 x2 x3 x4 v) : self.merge_int y1 y2 y3 y4 v := by
  apply self.merge_n_bytes_eqm 4 #v[x1,x2,x3,x4] _ v _ hm
  exact ⟨h1, h2, h3, h4, trivial⟩

theorem merge_int_value_eqm (self : CEndianSig) (x1 x2 x3 x4 v v' : Int)
    (h : Z.modulo v (Z.pow 2 32) = Z.modulo v' (Z.pow 2 32))
    (hm : self.merge_int x1 x2 x3 x4 v) : self.merge_int x1 x2 x3 x4 v' :=
  self.merge_n_bytes_value_eqm 4 _ v v' h hm

theorem merge_int64_eqm (self : CEndianSig) (x1 x2 x3 x4 x5 x6 x7 x8 y1 y2 y3 y4 y5 y6 y7 y8 v : Int)
    (h1 : Byte.eqm x1 y1)
    (h2 : Byte.eqm x2 y2)
    (h3 : Byte.eqm x3 y3)
    (h4 : Byte.eqm x4 y4)
    (h5 : Byte.eqm x5 y5)
    (h6 : Byte.eqm x6 y6)
    (h7 : Byte.eqm x7 y7)
    (h8 : Byte.eqm x8 y8)
    (hm : self.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v) : self.merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 v := by
  apply self.merge_n_bytes_eqm 8 #v[x1,x2,x3,x4,x5,x6,x7,x8] _ v _ hm
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, trivial⟩

theorem merge_int64_value_eqm (self : CEndianSig) (x1 x2 x3 x4 x5 x6 x7 x8 v v' : Int)
    (h : Z.modulo v (Z.pow 2 64) = Z.modulo v' (Z.pow 2 64))
    (hm : self.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v) : self.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v' :=
  self.merge_n_bytes_value_eqm 8 _ v v' h hm

end CEndianSig

namespace BigEndian

abbrev bytes_eqm := byte_vector_eqm

def n_bytes_to_Z : (n : Nat) → Vector Int n → Int
  | 0, _ => 0
  | n + 1, v =>
      Z.modulo (vector_head v) (Z.pow 2 8) *
          Z.pow 2 (8 * Int.ofNat n) +
        n_bytes_to_Z n (vector_tail v)

def Z_to_n_bytes (v : Int) : (length : Nat) → Vector Int length
  | 0 => #v[]
  | n + 1 =>
      vector_cons
        (Z.modulo (Z.div v (Z.pow 2 (8 * Int.ofNat n))) (Z.pow 2 8))
        (Z_to_n_bytes v n)

theorem n_bytes_to_Z_cons (b : Int) (n : Nat) (v : Vector Int n) :
    n_bytes_to_Z (n + 1) (vector_cons b v) =
      Z.modulo b (Z.pow 2 8) * Z.pow 2 (8 * Int.ofNat n) +
        n_bytes_to_Z n v := by
  simp [n_bytes_to_Z, vector_head_cons, vector_tail_cons]

theorem Z_to_n_bytes_succ (v : Int) (length : Nat) :
    Z_to_n_bytes v (length + 1) =
      vector_cons
        (Z.modulo (Z.div v (Z.pow 2 (8 * Int.ofNat length))) (Z.pow 2 8))
        (Z_to_n_bytes v length) := rfl

def merge_n_bytes (n : Nat) (v : Vector Int n) (x : Int) : Prop :=
  Z.modulo x (Z.pow 2 (8 * Int.ofNat n)) = n_bytes_to_Z n v

def merge_short (x1 x2 y : Int) : Prop :=
  Z.modulo y (Z.pow 2 16) =
    Z.modulo x1 (Z.pow 2 8) * Z.pow 2 8 +
      Z.modulo x2 (Z.pow 2 8)

def merge_int (x1 x2 x3 x4 y : Int) : Prop :=
  Z.modulo y (Z.pow 2 32) =
    Z.modulo x1 (Z.pow 2 8) * Z.pow 2 24 +
    Z.modulo x2 (Z.pow 2 8) * Z.pow 2 16 +
    Z.modulo x3 (Z.pow 2 8) * Z.pow 2 8 +
    Z.modulo x4 (Z.pow 2 8)

def merge_int64 (x1 x2 x3 x4 x5 x6 x7 x8 y : Int) : Prop :=
  Z.modulo y (Z.pow 2 64) =
    Z.modulo x1 (Z.pow 2 8) * Z.pow 2 56 +
    Z.modulo x2 (Z.pow 2 8) * Z.pow 2 48 +
    Z.modulo x3 (Z.pow 2 8) * Z.pow 2 40 +
    Z.modulo x4 (Z.pow 2 8) * Z.pow 2 32 +
    Z.modulo x5 (Z.pow 2 8) * Z.pow 2 24 +
    Z.modulo x6 (Z.pow 2 8) * Z.pow 2 16 +
    Z.modulo x7 (Z.pow 2 8) * Z.pow 2 8 +
    Z.modulo x8 (Z.pow 2 8)

theorem eqm_bytes_to_Z_eq (n : Nat) (v1 v2 : Vector Int n)
    (h : bytes_eqm n v1 v2) : n_bytes_to_Z n v1 = n_bytes_to_Z n v2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Byte.eqm (vector_head v1) (vector_head v2) ∧
        bytes_eqm n (vector_tail v1) (vector_tail v2) at h
      change
        Z.modulo (vector_head v1) (Z.pow 2 8) * Z.pow 2 (8 * Int.ofNat n) +
            n_bytes_to_Z n (vector_tail v1) =
          Z.modulo (vector_head v2) (Z.pow 2 8) * Z.pow 2 (8 * Int.ofNat n) +
            n_bytes_to_Z n (vector_tail v2)
      have hm := Byte.eqm_mod_eq _ _ h.1
      change Z.modulo (vector_head v1) 256 = Z.modulo (vector_head v2) 256 at hm
      rw [show Z.pow 2 8 = 256 by decide, hm, ih _ _ h.2]

theorem Z_to_n_bytes_to_Z (length : Nat) (v : Int) :
    n_bytes_to_Z length (Z_to_n_bytes v length) =
      Z.modulo v (Z.pow 2 (8 * Int.ofNat length)) := by
  induction length with
  | zero => simp [n_bytes_to_Z, Z.pow, Z.modulo]
  | succ n ih =>
      rw [Z_to_n_bytes_succ, n_bytes_to_Z_cons, ih]
      rw [show Z.pow 2 8 = 256 by decide]
      rw [show Z.modulo (Z.modulo
          (Z.div v (Z.pow 2 (8 * Int.ofNat n))) 256) 256 =
          Z.modulo (Z.div v (Z.pow 2 (8 * Int.ofNat n))) 256 by
        exact Int.fmod_fmod _ _]
      rw [pow_bytes_succ]
      exact (Zmod_recombine v 256 (Z.pow 2 (8 * Int.ofNat n))
        (by decide) (pow_bytes_pos n)).symm

theorem n_bytes_to_Z_range (n : Nat) (v : Vector Int n) :
    0 ≤ n_bytes_to_Z n v ∧ n_bytes_to_Z n v < Z.pow 2 (8 * Int.ofNat n) := by
  induction n with
  | zero => simp [n_bytes_to_Z, Z.pow]
  | succ n ih =>
      let b := vector_head v
      let tail := vector_tail v
      let q := Z.pow 2 (8 * Int.ofNat n)
      have hq : 0 < q := pow_bytes_pos n
      have hb0 : 0 ≤ Z.modulo b 256 := Int.fmod_nonneg_of_pos b (by decide)
      have hbhi : Z.modulo b 256 < 256 := Int.fmod_lt_of_pos b (by decide)
      have ht := ih tail
      have hb_le : Z.modulo b 256 ≤ 255 := by omega
      have ht_le : n_bytes_to_Z n tail ≤ q - 1 := by omega
      change
        0 ≤ Z.modulo b (Z.pow 2 8) * q + n_bytes_to_Z n tail ∧
          Z.modulo b (Z.pow 2 8) * q + n_bytes_to_Z n tail <
            Z.pow 2 (8 * Int.ofNat (n + 1))
      rw [show Z.pow 2 8 = 256 by decide, pow_bytes_succ]
      constructor
      · exact Int.add_nonneg
          (Int.mul_nonneg hb0 (Int.le_of_lt hq)) ht.1
      · have hmul : Z.modulo b 256 * q ≤ 255 * q :=
          Int.mul_le_mul_of_nonneg_right hb_le (Int.le_of_lt hq)
        calc
          Z.modulo b 256 * q + n_bytes_to_Z n tail ≤
              255 * q + (q - 1) := Int.add_le_add hmul ht_le
          _ < 256 * q := by omega

theorem merge_n_bytes_self (n : Nat) (v : Vector Int n) :
    merge_n_bytes n v (n_bytes_to_Z n v) := by
  unfold merge_n_bytes Z.modulo
  exact Int.fmod_eq_of_lt (n_bytes_to_Z_range n v).1 (n_bytes_to_Z_range n v).2

theorem merge_byte_equiv_merge_n_bytes (x y : Int) :
    Byte.eqm x y ↔ merge_n_bytes 1 #v[x] y := by
  simp [merge_n_bytes, n_bytes_to_Z, vector_head, Z.pow]
  rw [byte_eqm_iff_mod_eq]
  exact eq_comm

theorem merge_short_equiv_merge_n_bytes (x1 x2 y : Int) :
    merge_short x1 x2 y ↔ merge_n_bytes 2 #v[x1, x2] y := by
  simp [merge_short, merge_n_bytes, n_bytes_to_Z, vector_head, vector_tail,
    Z.pow, Z.modulo]

theorem merge_int_equiv_merge_n_bytes (x1 x2 x3 x4 y : Int) :
    merge_int x1 x2 x3 x4 y ↔ merge_n_bytes 4 #v[x1, x2, x3, x4] y := by
  simp [merge_int, merge_n_bytes, n_bytes_to_Z, vector_head, vector_tail,
    Z.pow, Z.modulo]
  constructor <;> intro h <;> omega

theorem merge_int64_equiv_merge_n_bytes
    (x1 x2 x3 x4 x5 x6 x7 x8 y : Int) :
    merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y ↔
      merge_n_bytes 8 #v[x1, x2, x3, x4, x5, x6, x7, x8] y := by
  simp [merge_int64, merge_n_bytes, n_bytes_to_Z, vector_head, vector_tail,
    Z.pow, Z.modulo]
  constructor <;> intro h <;> omega

theorem merge_short_eqm (x1 x2 y1 y2 v : Int)
    (h1 : Byte.eqm x1 y1) (h2 : Byte.eqm x2 y2)
    (h : merge_short x1 x2 v) : merge_short y1 y2 v := by
  have hm1 := Byte.eqm_mod_eq _ _ h1
  have hm2 := Byte.eqm_mod_eq _ _ h2
  unfold merge_short at h ⊢
  change Z.modulo x1 256 = Z.modulo y1 256 at hm1
  change Z.modulo x2 256 = Z.modulo y2 256 at hm2
  rw [show Z.pow 2 8 = 256 by decide, ← hm1, ← hm2]
  exact h

theorem merge_int_eqm (x1 x2 x3 x4 y1 y2 y3 y4 v : Int)
    (h1 : Byte.eqm x1 y1) (h2 : Byte.eqm x2 y2)
    (h3 : Byte.eqm x3 y3) (h4 : Byte.eqm x4 y4)
    (h : merge_int x1 x2 x3 x4 v) : merge_int y1 y2 y3 y4 v := by
  have hm1 := Byte.eqm_mod_eq _ _ h1
  have hm2 := Byte.eqm_mod_eq _ _ h2
  have hm3 := Byte.eqm_mod_eq _ _ h3
  have hm4 := Byte.eqm_mod_eq _ _ h4
  unfold merge_int at h ⊢
  change Z.modulo x1 256 = Z.modulo y1 256 at hm1
  change Z.modulo x2 256 = Z.modulo y2 256 at hm2
  change Z.modulo x3 256 = Z.modulo y3 256 at hm3
  change Z.modulo x4 256 = Z.modulo y4 256 at hm4
  rw [show Z.pow 2 8 = 256 by decide, ← hm1, ← hm2, ← hm3, ← hm4]
  exact h

theorem merge_int64_eqm
    (x1 x2 x3 x4 x5 x6 x7 x8 y1 y2 y3 y4 y5 y6 y7 y8 v : Int)
    (h1 : Byte.eqm x1 y1) (h2 : Byte.eqm x2 y2)
    (h3 : Byte.eqm x3 y3) (h4 : Byte.eqm x4 y4)
    (h5 : Byte.eqm x5 y5) (h6 : Byte.eqm x6 y6)
    (h7 : Byte.eqm x7 y7) (h8 : Byte.eqm x8 y8)
    (h : merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v) :
    merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 v := by
  have hm1 := Byte.eqm_mod_eq _ _ h1
  have hm2 := Byte.eqm_mod_eq _ _ h2
  have hm3 := Byte.eqm_mod_eq _ _ h3
  have hm4 := Byte.eqm_mod_eq _ _ h4
  have hm5 := Byte.eqm_mod_eq _ _ h5
  have hm6 := Byte.eqm_mod_eq _ _ h6
  have hm7 := Byte.eqm_mod_eq _ _ h7
  have hm8 := Byte.eqm_mod_eq _ _ h8
  unfold merge_int64 at h ⊢
  change Z.modulo x1 256 = Z.modulo y1 256 at hm1
  change Z.modulo x2 256 = Z.modulo y2 256 at hm2
  change Z.modulo x3 256 = Z.modulo y3 256 at hm3
  change Z.modulo x4 256 = Z.modulo y4 256 at hm4
  change Z.modulo x5 256 = Z.modulo y5 256 at hm5
  change Z.modulo x6 256 = Z.modulo y6 256 at hm6
  change Z.modulo x7 256 = Z.modulo y7 256 at hm7
  change Z.modulo x8 256 = Z.modulo y8 256 at hm8
  rw [show Z.pow 2 8 = 256 by decide, ← hm1, ← hm2, ← hm3, ← hm4,
    ← hm5, ← hm6, ← hm7, ← hm8]
  exact h

theorem merge_short_value_eqm (x1 x2 v v' : Int)
    (hm : Z.modulo v (Z.pow 2 16) = Z.modulo v' (Z.pow 2 16))
    (h : merge_short x1 x2 v) : merge_short x1 x2 v' := by
  unfold merge_short at h ⊢
  rw [← hm]
  exact h

theorem merge_int_value_eqm (x1 x2 x3 x4 v v' : Int)
    (hm : Z.modulo v (Z.pow 2 32) = Z.modulo v' (Z.pow 2 32))
    (h : merge_int x1 x2 x3 x4 v) : merge_int x1 x2 x3 x4 v' := by
  unfold merge_int at h ⊢
  rw [← hm]
  exact h

theorem merge_int64_value_eqm (x1 x2 x3 x4 x5 x6 x7 x8 v v' : Int)
    (hm : Z.modulo v (Z.pow 2 64) = Z.modulo v' (Z.pow 2 64))
    (h : merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v) :
    merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v' := by
  unfold merge_int64 at h ⊢
  rw [← hm]
  exact h

end BigEndian

def BigEndian : CEndianSig where
  n_bytes_to_Z := BigEndian.n_bytes_to_Z
  Z_to_n_bytes := BigEndian.Z_to_n_bytes
  eqm_bytes_to_Z_eq := BigEndian.eqm_bytes_to_Z_eq
  Z_to_n_bytes_to_Z := BigEndian.Z_to_n_bytes_to_Z
  n_bytes_to_Z_single := by
    intro x
    simp [BigEndian.n_bytes_to_Z, vector_head, Z.pow]

namespace LittleEndian

abbrev bytes_eqm := byte_vector_eqm

def n_bytes_to_Z : (n : Nat) → Vector Int n → Int
  | 0, _ => 0
  | n + 1, v =>
      Z.modulo (vector_head v) (Z.pow 2 8) +
        Z.pow 2 8 * n_bytes_to_Z n (vector_tail v)

def Z_to_n_bytes (v : Int) : (length : Nat) → Vector Int length
  | 0 => #v[]
  | n + 1 =>
      vector_cons (Z.modulo v (Z.pow 2 8))
        (Z_to_n_bytes (Z.div v (Z.pow 2 8)) n)

def merge_n_bytes (n : Nat) (v : Vector Int n) (x : Int) : Prop :=
  Z.modulo x (Z.pow 2 (8 * Int.ofNat n)) = n_bytes_to_Z n v

def merge_short (x1 x2 y : Int) : Prop :=
  Z.modulo y (Z.pow 2 16) =
    Z.modulo x1 (Z.pow 2 8) + Z.modulo x2 (Z.pow 2 8) * Z.pow 2 8

def merge_int (x1 x2 x3 x4 y : Int) : Prop :=
  Z.modulo y (Z.pow 2 32) =
    Z.modulo x1 (Z.pow 2 8) +
    Z.modulo x2 (Z.pow 2 8) * Z.pow 2 8 +
    Z.modulo x3 (Z.pow 2 8) * Z.pow 2 16 +
    Z.modulo x4 (Z.pow 2 8) * Z.pow 2 24

def merge_int64 (x1 x2 x3 x4 x5 x6 x7 x8 y : Int) : Prop :=
  Z.modulo y (Z.pow 2 64) =
    Z.modulo x1 (Z.pow 2 8) +
    Z.modulo x2 (Z.pow 2 8) * Z.pow 2 8 +
    Z.modulo x3 (Z.pow 2 8) * Z.pow 2 16 +
    Z.modulo x4 (Z.pow 2 8) * Z.pow 2 24 +
    Z.modulo x5 (Z.pow 2 8) * Z.pow 2 32 +
    Z.modulo x6 (Z.pow 2 8) * Z.pow 2 40 +
    Z.modulo x7 (Z.pow 2 8) * Z.pow 2 48 +
    Z.modulo x8 (Z.pow 2 8) * Z.pow 2 56

theorem n_bytes_to_Z_cons (b : Int) (n : Nat) (v : Vector Int n) :
    n_bytes_to_Z (n + 1) (vector_cons b v) =
      Z.modulo b (Z.pow 2 8) + Z.pow 2 8 * n_bytes_to_Z n v := by
  simp [n_bytes_to_Z, vector_head_cons, vector_tail_cons]

theorem eqm_bytes_to_Z_eq (n : Nat) (v1 v2 : Vector Int n)
    (h : bytes_eqm n v1 v2) : n_bytes_to_Z n v1 = n_bytes_to_Z n v2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Byte.eqm (vector_head v1) (vector_head v2) ∧
        bytes_eqm n (vector_tail v1) (vector_tail v2) at h
      change
        Z.modulo (vector_head v1) (Z.pow 2 8) +
            Z.pow 2 8 * n_bytes_to_Z n (vector_tail v1) =
          Z.modulo (vector_head v2) (Z.pow 2 8) +
            Z.pow 2 8 * n_bytes_to_Z n (vector_tail v2)
      have hm := Byte.eqm_mod_eq _ _ h.1
      change Z.modulo (vector_head v1) 256 = Z.modulo (vector_head v2) 256 at hm
      rw [show Z.pow 2 8 = 256 by decide, hm, ih _ _ h.2]

theorem Z_to_n_bytes_to_Z (length : Nat) (v : Int) :
    n_bytes_to_Z length (Z_to_n_bytes v length) =
      Z.modulo v (Z.pow 2 (8 * Int.ofNat length)) := by
  induction length generalizing v with
  | zero => simp [n_bytes_to_Z, Z.pow, Z.modulo]
  | succ n ih =>
      rw [show Z_to_n_bytes v (n + 1) =
        vector_cons (Z.modulo v (Z.pow 2 8))
          (Z_to_n_bytes (Z.div v (Z.pow 2 8)) n) by rfl]
      rw [n_bytes_to_Z_cons]
      rw [show Z.modulo (Z.modulo v (Z.pow 2 8)) (Z.pow 2 8) =
        Z.modulo v (Z.pow 2 8) by
          unfold Z.modulo
          exact Int.fmod_fmod _ _]
      change
        Z.modulo v (Z.pow 2 8) + Z.pow 2 8 *
            n_bytes_to_Z n (Z_to_n_bytes (Z.div v (Z.pow 2 8)) n) =
          Z.modulo v (Z.pow 2 (8 * Int.ofNat (n + 1)))
      rw [ih]
      rw [show Z.pow 2 8 = 256 by decide, pow_bytes_succ]
      have h := Zmod_recombine v (Z.pow 2 (8 * Int.ofNat n)) 256
        (pow_bytes_pos n) (by decide)
      rw [show 256 * Z.pow 2 (8 * Int.ofNat n) =
        Z.pow 2 (8 * Int.ofNat n) * 256 by ac_rfl]
      calc
        Z.modulo v 256 + 256 * Z.modulo (Z.div v 256)
            (Z.pow 2 (8 * Int.ofNat n)) =
            Z.modulo (Z.div v 256) (Z.pow 2 (8 * Int.ofNat n)) * 256 +
              Z.modulo v 256 := by ac_rfl
        _ = Z.modulo v (Z.pow 2 (8 * Int.ofNat n) * 256) := h.symm

theorem n_bytes_to_Z_range (n : Nat) (v : Vector Int n) :
    0 ≤ n_bytes_to_Z n v ∧ n_bytes_to_Z n v < Z.pow 2 (8 * Int.ofNat n) := by
  induction n with
  | zero => simp [n_bytes_to_Z, Z.pow]
  | succ n ih =>
      let b := vector_head v
      let tail := vector_tail v
      let q := Z.pow 2 (8 * Int.ofNat n)
      have hb0 : 0 ≤ Z.modulo b 256 := Int.fmod_nonneg_of_pos b (by decide)
      have hbhi : Z.modulo b 256 < 256 := Int.fmod_lt_of_pos b (by decide)
      have ht := ih tail
      have hb_le : Z.modulo b 256 ≤ 255 := by omega
      have ht_le : n_bytes_to_Z n tail ≤ q - 1 := by omega
      change
        0 ≤ Z.modulo b (Z.pow 2 8) + Z.pow 2 8 * n_bytes_to_Z n tail ∧
          Z.modulo b (Z.pow 2 8) + Z.pow 2 8 * n_bytes_to_Z n tail <
            Z.pow 2 (8 * Int.ofNat (n + 1))
      rw [show Z.pow 2 8 = 256 by decide, pow_bytes_succ]
      constructor
      · exact Int.add_nonneg hb0 (Int.mul_nonneg (by decide) ht.1)
      · have hmul : 256 * n_bytes_to_Z n tail ≤ 256 * (q - 1) :=
          Int.mul_le_mul_of_nonneg_left ht_le (by decide)
        calc
          Z.modulo b 256 + 256 * n_bytes_to_Z n tail ≤
              255 + 256 * (q - 1) := Int.add_le_add hb_le hmul
          _ < 256 * q := by omega

theorem merge_n_bytes_self (n : Nat) (v : Vector Int n) :
    merge_n_bytes n v (n_bytes_to_Z n v) := by
  unfold merge_n_bytes Z.modulo
  exact Int.fmod_eq_of_lt (n_bytes_to_Z_range n v).1 (n_bytes_to_Z_range n v).2

theorem merge_byte_equiv_merge_n_bytes (x y : Int) :
    Byte.eqm x y ↔ merge_n_bytes 1 #v[x] y := by
  simp [merge_n_bytes, n_bytes_to_Z, vector_head, Z.pow]
  rw [byte_eqm_iff_mod_eq]
  exact eq_comm

theorem merge_short_equiv_merge_n_bytes (x1 x2 y : Int) :
    merge_short x1 x2 y ↔ merge_n_bytes 2 #v[x1, x2] y := by
  simp [merge_short, merge_n_bytes, n_bytes_to_Z, vector_head, vector_tail,
    Z.pow, Z.modulo]
  constructor <;> intro h <;> omega

theorem merge_int_equiv_merge_n_bytes (x1 x2 x3 x4 y : Int) :
    merge_int x1 x2 x3 x4 y ↔ merge_n_bytes 4 #v[x1, x2, x3, x4] y := by
  simp [merge_int, merge_n_bytes, n_bytes_to_Z, vector_head, vector_tail,
    Z.pow, Z.modulo]
  constructor <;> intro h <;> omega

theorem merge_int64_equiv_merge_n_bytes
    (x1 x2 x3 x4 x5 x6 x7 x8 y : Int) :
    merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y ↔
      merge_n_bytes 8 #v[x1, x2, x3, x4, x5, x6, x7, x8] y := by
  simp [merge_int64, merge_n_bytes, n_bytes_to_Z, vector_head, vector_tail,
    Z.pow, Z.modulo]
  constructor <;> intro h <;> omega

theorem merge_short_eqm (x1 x2 y1 y2 v : Int)
    (h1 : Byte.eqm x1 y1) (h2 : Byte.eqm x2 y2)
    (h : merge_short x1 x2 v) : merge_short y1 y2 v := by
  have hm1 := Byte.eqm_mod_eq _ _ h1
  have hm2 := Byte.eqm_mod_eq _ _ h2
  unfold merge_short at h ⊢
  change Z.modulo x1 256 = Z.modulo y1 256 at hm1
  change Z.modulo x2 256 = Z.modulo y2 256 at hm2
  rw [show Z.pow 2 8 = 256 by decide, ← hm1, ← hm2]
  exact h

theorem merge_int_eqm (x1 x2 x3 x4 y1 y2 y3 y4 v : Int)
    (h1 : Byte.eqm x1 y1) (h2 : Byte.eqm x2 y2)
    (h3 : Byte.eqm x3 y3) (h4 : Byte.eqm x4 y4)
    (h : merge_int x1 x2 x3 x4 v) : merge_int y1 y2 y3 y4 v := by
  have hm1 := Byte.eqm_mod_eq _ _ h1
  have hm2 := Byte.eqm_mod_eq _ _ h2
  have hm3 := Byte.eqm_mod_eq _ _ h3
  have hm4 := Byte.eqm_mod_eq _ _ h4
  unfold merge_int at h ⊢
  change Z.modulo x1 256 = Z.modulo y1 256 at hm1
  change Z.modulo x2 256 = Z.modulo y2 256 at hm2
  change Z.modulo x3 256 = Z.modulo y3 256 at hm3
  change Z.modulo x4 256 = Z.modulo y4 256 at hm4
  rw [show Z.pow 2 8 = 256 by decide, ← hm1, ← hm2, ← hm3, ← hm4]
  exact h

theorem merge_int64_eqm
    (x1 x2 x3 x4 x5 x6 x7 x8 y1 y2 y3 y4 y5 y6 y7 y8 v : Int)
    (h1 : Byte.eqm x1 y1) (h2 : Byte.eqm x2 y2)
    (h3 : Byte.eqm x3 y3) (h4 : Byte.eqm x4 y4)
    (h5 : Byte.eqm x5 y5) (h6 : Byte.eqm x6 y6)
    (h7 : Byte.eqm x7 y7) (h8 : Byte.eqm x8 y8)
    (h : merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v) :
    merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 v := by
  have hm1 := Byte.eqm_mod_eq _ _ h1
  have hm2 := Byte.eqm_mod_eq _ _ h2
  have hm3 := Byte.eqm_mod_eq _ _ h3
  have hm4 := Byte.eqm_mod_eq _ _ h4
  have hm5 := Byte.eqm_mod_eq _ _ h5
  have hm6 := Byte.eqm_mod_eq _ _ h6
  have hm7 := Byte.eqm_mod_eq _ _ h7
  have hm8 := Byte.eqm_mod_eq _ _ h8
  unfold merge_int64 at h ⊢
  change Z.modulo x1 256 = Z.modulo y1 256 at hm1
  change Z.modulo x2 256 = Z.modulo y2 256 at hm2
  change Z.modulo x3 256 = Z.modulo y3 256 at hm3
  change Z.modulo x4 256 = Z.modulo y4 256 at hm4
  change Z.modulo x5 256 = Z.modulo y5 256 at hm5
  change Z.modulo x6 256 = Z.modulo y6 256 at hm6
  change Z.modulo x7 256 = Z.modulo y7 256 at hm7
  change Z.modulo x8 256 = Z.modulo y8 256 at hm8
  rw [show Z.pow 2 8 = 256 by decide, ← hm1, ← hm2, ← hm3, ← hm4,
    ← hm5, ← hm6, ← hm7, ← hm8]
  exact h

theorem merge_short_value_eqm (x1 x2 v v' : Int)
    (hm : Z.modulo v (Z.pow 2 16) = Z.modulo v' (Z.pow 2 16))
    (h : merge_short x1 x2 v) : merge_short x1 x2 v' := by
  unfold merge_short at h ⊢
  rw [← hm]
  exact h

theorem merge_int_value_eqm (x1 x2 x3 x4 v v' : Int)
    (hm : Z.modulo v (Z.pow 2 32) = Z.modulo v' (Z.pow 2 32))
    (h : merge_int x1 x2 x3 x4 v) : merge_int x1 x2 x3 x4 v' := by
  unfold merge_int at h ⊢
  rw [← hm]
  exact h

theorem merge_int64_value_eqm (x1 x2 x3 x4 x5 x6 x7 x8 v v' : Int)
    (hm : Z.modulo v (Z.pow 2 64) = Z.modulo v' (Z.pow 2 64))
    (h : merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v) :
    merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v' := by
  unfold merge_int64 at h ⊢
  rw [← hm]
  exact h

end LittleEndian

def LittleEndian : CEndianSig where
  n_bytes_to_Z := LittleEndian.n_bytes_to_Z
  Z_to_n_bytes := LittleEndian.Z_to_n_bytes
  eqm_bytes_to_Z_eq := LittleEndian.eqm_bytes_to_Z_eq
  Z_to_n_bytes_to_Z := LittleEndian.Z_to_n_bytes_to_Z
  n_bytes_to_Z_single := by
    intro x
    simp [LittleEndian.n_bytes_to_Z, vector_head, Z.pow]

end SimpleC.SL.CArch

-- Shared by C layout and the storage rules; this must be available before
-- CNotation, not independently defaulted by the assertion library.
namespace SimpleC.SL.CommonAssertion

class SacArchContext where
  Arch : SimpleC.SL.CArch.CArchSig

instance (priority := low) defaultSacArchContext : SacArchContext :=
  ⟨SimpleC.SL.CArch.Arch32⟩

end SimpleC.SL.CommonAssertion
