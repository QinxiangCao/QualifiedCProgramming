import SimpleC.SL.LeanPrinterPrelude
namespace SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_lib
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 1000000

def stone_value : Nat → List Int → Int → Int
  | 0, _, _ => 0
  | rest+1, xs, lo => max (Znth lo xs 0 - stone_value rest xs (lo+1))
      (Znth (lo+rest) xs 0 - stone_value rest xs lo)
def stone_score (xs : List Int) (lo hi : Int) : Int := stone_value (hi-lo+1).toNat xs lo
def StoneResult (xs : List Int) (result : Int) : Prop :=
  result = if 0 < stone_score xs 0 (Zlength xs-1) then 1 else 0
def SGPiles (xs : List Int) : Prop := ∀ i, 0 ≤ i ∧ i < Zlength xs → 1 ≤ Znth i xs 0 ∧ Znth i xs 0 ≤ 500
def SGShape (table : List (List Int)) (n : Int) : Prop :=
  Zlength table = n ∧ ∀ i, 0 ≤ i ∧ i < n → Zlength (Znth i table []) = n
def SGBounded (table : List (List Int)) (n : Int) : Prop :=
  ∀ i j, 0 ≤ i ∧ i < n → 0 ≤ j ∧ j < n → -250000 ≤ Znth j (Znth i table []) 0 ∧ Znth j (Znth i table []) 0 ≤ 250000
def SGOuter (xs : List Int) (table : List (List Int)) (n i : Int) : Prop :=
  ∀ r c, 0 ≤ r ∧ r ≤ c → c < n → i < r → Znth c (Znth r table []) 0 = stone_score xs r c
def SGInner (xs : List Int) (table : List (List Int)) (n i j : Int) : Prop :=
  SGOuter xs table n i ∧ ∀ c, i ≤ c ∧ c < j → Znth c (Znth i table []) 0 = stone_score xs i c
def SGUpdate (table : List (List Int)) (i j v : Int) : List (List Int) :=
  replace_Znth i (replace_Znth j v (Znth i table [])) table
noncomputable def SGRest (p n i row_ptr : Int) (table : List (List Int)) : Assertion :=
  ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2.missing_i p n i row_ptr table

theorem stone_diagonal (xs : List Int) (i : Int) : stone_score xs i i = Znth i xs 0 := by
  simp only [stone_score, Int.sub_self, Int.zero_add, Int.toNat_one, stone_value, Int.natCast_zero, Int.add_zero, Int.sub_zero, max_self]

theorem stone_recurrence (xs : List Int) (i j : Int) (h : i < j) :
    stone_score xs i j = max (Znth i xs 0 - stone_score xs (i+1) j) (Znth j xs 0 - stone_score xs i (j-1)) := by
  unfold stone_score
  rw [show j-(i+1)+1=j-i from by omega,show j-1-i+1=j-i from by omega]
  rw [show (j-i+1).toNat=(j-i).toNat+1 from by omega]
  simp only [stone_value]
  rw [show i+((j-i).toNat:Int)=j from by omega]

theorem stone_value_bound (len : Nat) (xs : List Int) (lo : Int)
    (hb : SGPiles xs) (hlo : 0 ≤ lo) (hhi : lo+len ≤ Zlength xs) :
    -500*(len:Int) ≤ stone_value len xs lo ∧ stone_value len xs lo ≤ 500*(len:Int) := by
  induction len generalizing lo with
  | zero => simp only [stone_value, Int.natCast_zero, Int.mul_zero, le_refl, and_self]
  | succ len ih =>
    have hl := hb lo (by omega)
    have hr := hb (lo+len) (by omega)
    have hleft := ih (lo+1) (by omega) (by omega)
    have hright := ih lo hlo (by omega)
    simp only [stone_value, Nat.cast_add, Nat.cast_one]
    constructor
    · have := le_max_left (Znth lo xs 0-stone_value len xs (lo+1)) (Znth (lo+len) xs 0-stone_value len xs lo)
      omega
    · apply max_le <;> omega

theorem stone_score_bound (xs : List Int) (n i j : Int) (hb : SGPiles xs)
    (hlen : Zlength xs=n) (hij : 0 ≤ i ∧ i ≤ j) (hj : j<n) (hn : n≤500) :
    -250000 ≤ stone_score xs i j ∧ stone_score xs i j ≤ 250000 := by
  have h := stone_value_bound (j-i+1).toNat xs i hb hij.1 (by omega)
  change -250000 ≤ stone_value (j-i+1).toNat xs i ∧ stone_value (j-i+1).toNat xs i ≤ 250000
  omega

theorem SGUpdate_shape (table : List (List Int)) (n i j v : Int)
    (hs : SGShape table n) (hi : 0≤i ∧ i<n) (hj : 0≤j ∧ j<n) : SGShape (SGUpdate table i j v) n := by
  rcases hs with ⟨hlen,hrows⟩
  constructor
  · simpa only [SGUpdate, Zlength_replace_Znth] using hlen
  · intro r hr
    unfold SGUpdate
    by_cases he : r=i
    · subst r
      rw [Znth_replace_Znth_Same [] table i _ (by omega), Zlength_replace_Znth]
      exact hrows i hi
    · rw [Znth_replace_Znth_Diff [] table i r _ (by omega) (by omega) (Ne.symm he)]
      exact hrows r hr

theorem SGUpdate_same (table : List (List Int)) (n i j v : Int)
    (hs : SGShape table n) (hi : 0≤i ∧ i<n) (hj : 0≤j ∧ j<n) :
    Znth j (Znth i (SGUpdate table i j v) []) 0 = v := by
  have hlen := hs.1
  unfold SGUpdate
  rw [Znth_replace_Znth_Same [] table i _ (by omega)]
  exact Znth_replace_Znth_Same 0 (Znth i table []) j v (by rw [hs.2 i hi]; exact hj)

theorem SGUpdate_other (table : List (List Int)) (n i j v r c : Int)
    (hs : SGShape table n) (hi : 0≤i ∧ i<n) (hj : 0≤j ∧ j<n)
    (hr : 0≤r ∧ r<n) (hc : 0≤c ∧ c<n) (hne : r≠i ∨ c≠j) :
    Znth c (Znth r (SGUpdate table i j v) []) 0 = Znth c (Znth r table []) 0 := by
  have hlen := hs.1
  unfold SGUpdate
  by_cases he : r=i
  · subst r
    rw [Znth_replace_Znth_Same [] table i _ (by omega)]
    exact Znth_replace_Znth_Diff 0 (Znth i table []) j c v
      (by rw [hs.2 i hi]; exact hj) (by rw [hs.2 i hi]; exact hc) (by rcases hne with h|h <;> omega)
  · rw [Znth_replace_Znth_Diff [] table i r _ (by omega) (by omega) (Ne.symm he)]

theorem SGUpdate_bounded (table : List (List Int)) (n i j v : Int)
    (hs : SGShape table n) (hb : SGBounded table n) (hi : 0≤i ∧ i<n) (hj : 0≤j ∧ j<n)
    (hv : -250000≤v ∧ v≤250000) : SGBounded (SGUpdate table i j v) n := by
  intro r c hr hc
  by_cases hri : r=i
  · subst r
    by_cases hcj : c=j
    · subst c; rw [SGUpdate_same table n i j v hs hi hj]; exact hv
    · rw [SGUpdate_other table n i j v i c hs hi hj hi hc (Or.inr hcj)]; exact hb i c hi hc
  · rw [SGUpdate_other table n i j v r c hs hi hj hr hc (Or.inl hri)]; exact hb r c hr hc

theorem SGOuter_init (xs : List Int) (table : List (List Int)) (n : Int) : SGOuter xs table n (n-1) := by
  intro r c hr hc hi; omega

theorem SG_diagonal (xs : List Int) (table : List (List Int)) (n i : Int)
    (hs : SGShape table n) (ho : SGOuter xs table n i) (hi : 0≤i ∧ i<n) :
    SGInner xs (SGUpdate table i i (Znth i xs 0)) n i (i+1) := by
  constructor
  · intro r c hr hc hir
    rw [SGUpdate_other table n i i _ r c hs hi hi (by omega) (by omega) (Or.inl (by omega))]
    exact ho r c hr hc hir
  · intro c hc
    have he : c=i := by omega
    subst c
    rw [SGUpdate_same table n i i _ hs hi hi, stone_diagonal]

theorem SG_inner_step (xs : List Int) (table : List (List Int)) (n i j : Int)
    (hs : SGShape table n) (hin : SGInner xs table n i j) (hij : 0≤i ∧ i<j) (hjn : j<n) :
    SGInner xs (SGUpdate table i j (stone_score xs i j)) n i (j+1) := by
  constructor
  · intro r c hr hc hir
    rw [SGUpdate_other table n i j _ r c hs (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact hin.1 r c hr hc hir
  · intro c hc
    by_cases he : c=j
    · subst c; exact SGUpdate_same table n i j _ hs (by omega) (by omega)
    · rw [SGUpdate_other table n i j _ i c hs (by omega) (by omega) (by omega) (by omega) (Or.inr he)]
      exact hin.2 c (by omega)

theorem SG_row_done (xs : List Int) (table : List (List Int)) (n i j : Int)
    (hin : SGInner xs table n i j) (he : j=n) (hi : 0≤i ∧ i<n) : SGOuter xs table n (i-1) := by
  intro r c hr hc hir
  by_cases heq : r=i
  · subst r; exact hin.2 c (by omega)
  · exact hin.1 r c hr hc (by omega)

theorem SGShape_default (table : List (List Int)) (n : Int) (d : List Int) (hs : SGShape table n) :
    Zlength table=n ∧ ∀ r, 0≤r ∧ r<n → Zlength (Znth r table d)=n := by
  have hlen := hs.1
  refine ⟨hs.1, ?_⟩
  intro r hr
  rw [Znth_indep table r d [] (by omega)]
  exact hs.2 r hr

theorem SG_left_cell (xs : List Int) (table : List (List Int)) (n i j : Int)
    (hin : SGInner xs table n i j) (hij : 0≤i ∧ i<j) (hjn : j<n) :
    Znth j (Znth (i+1) table []) 0 = stone_score xs (i+1) j := hin.1 (i+1) j (by omega) hjn (by omega)
theorem SG_right_cell (xs : List Int) (table : List (List Int)) (n i j : Int)
    (hin : SGInner xs table n i j) (hij : 0≤i ∧ i<j) :
    Znth (j-1) (Znth i table []) 0 = stone_score xs i (j-1) := hin.2 (j-1) (by omega)
end SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_lib
