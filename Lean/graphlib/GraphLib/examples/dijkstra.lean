import GraphLib.examples.floyd
import ListLib.Base.Inductive

namespace GraphLib.examples.dijkstra
open AUXLib MaxMinLib GraphLib.LeanSupport
universe u v w p

section Nonnegative
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  (g : G) {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [ew : EdgeWeight G E] {weight_nonneg : ∀ e : E, Z_op_le (some 0) (weight g e)}
include emptypath singlepath concatpath destruct1npath weight_nonneg

theorem non_neg_epath (x : V) (es : List E) (z : V) (_h : valid_epath (P := P) g x es z) :
    Z_op_le (some 0) (epath_weight g es) := by
  have h : ∀ qs : List E, Z_op_le (some 0) (epath_weight g qs) := by
    intro qs
    induction qs with
    | nil => exact Z_op_le_refl _
    | cons e qs ih =>
        rw [epath_weight_cons]
        exact Z_op_plus_mono _ _ _ _ (weight_nonneg e) ih
  exact h es

theorem non_neg_loop (x : V) (es : List E) (h : valid_epath (P := P) g x es x) :
    Z_op_le (some 0) (epath_weight g es) := non_neg_epath g (weight_nonneg := weight_nonneg) x es x h

theorem valid_epath_non_neg (x : V) (es : List E) (z : V) (h : valid_epath (P := P) g x es z) :
    Z_op_le (some 0) (epath_weight g es) := non_neg_epath g (weight_nonneg := weight_nonneg) x es z h

theorem min_value_weight_epath_refl (x : V) : min_value_weight_epath (P := P) g x x (some 0) := by
  apply option_minimum_intro
  · exact fun es hp => non_neg_epath g (weight_nonneg := weight_nonneg) x es x hp
  · exact fun _ => ⟨[], valid_epath_empty g x, rfl⟩

theorem min_value_weight_epath_in_vset_refl (x : V) (S : V -> Prop) :
    min_value_weight_epath_in_vset (P := P) g x x S (some 0) := by
  apply option_minimum_intro
  · exact fun es hp => non_neg_epath g (weight_nonneg := weight_nonneg) x es x hp.1
  · exact fun _ => ⟨[], is_epath_through_vset_nil g x S, rfl⟩
end Nonnegative

theorem nat_min_bounded (n : Nat) (Q : Nat -> Prop) :
    (∃ m, m ≤ n ∧ Q m ∧ ∀ k, k < m -> ¬Q k) ∨ (∀ m, m ≤ n -> ¬Q m) := by
  classical
  induction n with
  | zero =>
      by_cases h : Q 0
      · exact Or.inl ⟨0, Nat.le_refl _, h, fun _ hk => by omega⟩
      · refine Or.inr (fun m hm => ?_)
        have he : m = 0 := by omega
        exact he ▸ h
  | succ n ih =>
      rcases ih with ⟨m, hm, hp, hmin⟩ | hn
      · exact Or.inl ⟨m, by omega, hp, hmin⟩
      · by_cases h : Q (n + 1)
        · exact Or.inl ⟨n + 1, Nat.le_refl _, h, fun k hk => hn k (by omega)⟩
        · exact Or.inr (fun m hm hp => by
            by_cases he : m = n + 1
            · exact h (he ▸ hp)
            · exact hn m (by omega) hp)

theorem nat_min_strong (n : Nat) (Q : Nat -> Prop) (hn : Q n) :
    ∃ m, Q m ∧ ∀ x, Q x -> m ≤ x := by
  rcases nat_min_bounded n Q with ⟨m, _, hm, hmin⟩ | hnone
  · refine ⟨m, hm, fun x hx => ?_⟩
    by_cases h : m ≤ x
    · exact h
    · exact (hmin x (by omega) hx).elim
  · exact (hnone n (Nat.le_refl _) hn).elim

theorem Z_min_strong (z : Int) (Q : Int -> Prop) (hz : Q z) (hpos : ∀ x, Q x -> 0 ≤ x) :
    ∃ m, Q m ∧ ∀ x, Q x -> m ≤ x := by
  have hz0 := hpos z hz
  have hzNat : (z.toNat : Int) = z := by omega
  obtain ⟨m, hm, hmin⟩ := nat_min_strong z.toNat (fun n => Q (n : Int)) (hzNat.symm ▸ hz)
  refine ⟨(m : Int), hm, fun x hx => ?_⟩
  have hx0 := hpos x hx
  have hxNat : (x.toNat : Int) = x := by omega
  have h := hmin x.toNat (hxNat.symm ▸ hx)
  omega

section Paths
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  (g : G) {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [ew : EdgeWeight G E] {weight_nonneg : ∀ e : E, Z_op_le (some 0) (weight g e)}
local notation "TH" => is_epath_through_vset (P := P)
local notation "MIN" => min_value_weight_epath_in_vset (P := P)
local notation "W" => epath_weight g
include weight_nonneg

theorem min_value_weight_epath_in_vset_exist (x z : V) (S : V -> Prop) : ∃ d, MIN g x z S d := by
  classical
  by_cases hfinite : ∃ es, TH g x es z S ∧ ∃ n, W es = some n
  · obtain ⟨es, hp, n, hn⟩ := hfinite
    obtain ⟨m, ⟨qs, hq, hqm⟩, hm⟩ := Z_min_strong n
      (fun n => ∃ es, TH g x es z S ∧ W es = some n) ⟨es, hp, hn⟩ (by
        rintro n ⟨es, hp, hn⟩
        have h := non_neg_epath g (weight_nonneg := weight_nonneg) x es z hp.1
        rw [hn] at h
        exact h)
    refine ⟨some m, option_minimum_intro ?_ (fun _ => ⟨qs, hq, hqm⟩)⟩
    intro es hp
    cases he : W es with
    | none => exact Z_op_le_none_r _
    | some n => exact hm n ⟨es, hp, he⟩
  · refine ⟨none, Or.inr ⟨?_, rfl⟩⟩
    intro es hp
    apply (Z_op_none_le_iff _).mpr
    cases he : W es with
    | none => rfl
    | some n => exact (hfinite ⟨es, hp, n, he⟩).elim

theorem min_value_weight_epath_exist (x z : V) : ∃ d, min_value_weight_epath (P := P) g x z d := by
  obtain ⟨d, hd⟩ := min_value_weight_epath_in_vset_exist g (weight_nonneg := weight_nonneg) x z (fun _ => True)
  refine ⟨d, option_minimum_intro ?_ ?_⟩
  · exact fun es hp => option_minimum_bound hd es ⟨hp, fun _ _ _ _ _ _ _ => trivial⟩
  · intro hn
    obtain ⟨es, hp, he⟩ := option_minimum_witness hd hn
    exact ⟨es, hp.1, he⟩

end Paths

section Greedy
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [step_aux_unique : StepUniqueDirected G V E] (g : G) {g_valid : gvalid g}
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [ew : EdgeWeight G E] {src : V} {weight_nonneg : ∀ e : E, Z_op_le (some 0) (weight g e)}
local notation "MIN" => min_value_weight_epath_in_vset (P := P)
include g_valid weight_nonneg

theorem dijkstra_greedy_choice_correct (x : V) (S : V -> Prop) (dist : V -> Option Int)
    (hinv : ∀ z, ¬S z -> MIN g src z S (dist z))
    (hmin : min_object_of_subset Z_op_le (fun z => ¬S z) dist x) :
    min_value_weight_epath (P := P) g src x (dist x) := by
  have hx := hinv x hmin.1
  apply option_minimum_intro
  · intro es hp
    obtain ⟨z, pre, suf, hpre, hz, hsuf, rfl⟩ :=
      is_epath_through_vset_greedy_cut (g_valid := g_valid) src es x S hp hmin.1
    rw [epath_weight_app_assoc]
    apply Z_op_le_trans _ _ _ (hmin.2 z hz)
    have h := Z_op_plus_mono _ _ _ _ (option_minimum_bound (hinv z hz) pre hpre)
      (non_neg_epath g (weight_nonneg := weight_nonneg) z suf x hsuf)
    simpa only [Z_op_plus_O_r] using h
  · intro hn
    obtain ⟨es, hp, he⟩ := option_minimum_witness hx hn
    exact ⟨es, hp.1, he⟩
end Greedy

section Visited
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  (g : G) {P : Type p} [path : Path G V E P]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [ew : EdgeWeight G E] {src : V}

theorem dijkstra_visited_keep (x z : V) (S : V -> Prop) (e : E) (dist : V -> Option Int)
    (hz : min_value_weight_epath (P := P) g src z (dist z))
    (hx : min_value_weight_epath_in_vset (P := P) g src x S (dist x))
    (hs : step_aux g e x z) : Z_op_le (dist z) (Z_op_plus (dist x) (weight g e)) := by
  classical
  by_cases hn : dist x = none
  · rw [hn, Z_op_plus_comm, Z_op_plus_none_r]
    exact Z_op_le_none_r _
  · obtain ⟨es, hp, he⟩ := option_minimum_witness hx hn
    have h := option_minimum_bound hz (es ++ [e]) (valid_epath_snoc g src es x z e hp.1 hs)
    simpa only [epath_weight_app_assoc, epath_weight_single, he] using h
end Visited

section Relax
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [step_aux_unique : StepUniqueDirected G V E] [simple_graph : SimpleGraph G V E]
  (g : G) {g_valid : gvalid g} {P : Type p} [path : Path G V E P]
  [emptypath : EmptyPath G V E P path] [singlepath : SinglePath G V E P path]
  [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [ew : EdgeWeight G E] {src : V} {weight_nonneg : ∀ e : E, Z_op_le (some 0) (weight g e)}
local notation "TH" => is_epath_through_vset (P := P)
local notation "MIN" => min_value_weight_epath_in_vset (P := P)
local notation "W" => epath_weight g
include g_valid weight_nonneg

omit simple_graph in
private theorem through_visited_bound (x z : V) (S : V -> Prop) (dist : V -> Option Int)
    (hvisited : ∀ y, S y -> MIN g src y S (dist y))
    (hz : MIN g src z S (dist z))
    (hcross : ∀ a b, S a -> ¬S b -> Z_op_le (dist a) (dist b)) (hx : ¬S x)
    (e f : E) (es : List E) (hp : TH g x (e :: f :: es) z S) :
    Z_op_le (dist z) (Z_op_plus (dist x) (W (e :: f :: es))) := by
  classical
  obtain ⟨y, hy, _, hsuf⟩ := is_epath_through_vset_app_inv x [e] (f :: es) z S hp (by simp) (by simp)
  have hb : Z_op_le (dist z) (Z_op_plus (dist y) (W (f :: es))) := by
    by_cases hn : dist y = none
    · rw [hn, Z_op_plus_comm, Z_op_plus_none_r]
      exact Z_op_le_none_r _
    · obtain ⟨qs, hq, hw⟩ := option_minimum_witness (hvisited y hy) hn
      have h := option_minimum_bound hz (qs ++ f :: es)
        (is_epath_through_vset_app (g_valid := g_valid) src qs y (f :: es) z S hq hsuf hy)
      simpa only [epath_weight_app_assoc, hw] using h
  apply Z_op_le_trans _ _ _ hb
  rw [epath_weight_cons]
  apply Z_op_plus_mono _ _ _ _ (hcross y x hy hx)
  have h := Z_op_plus_mono _ _ _ _ (weight_nonneg e) (Z_op_le_refl (W (f :: es)))
  simpa only [Z_op_plus_O_l] using h

theorem dijkstra_relax_edge_correct (x z : V) (e : E) (S : V -> Prop) (dist : V -> Option Int)
    (hinv1 : ∀ y, S y -> min_value_weight_epath (P := P) g src y (dist y) ∧ MIN g src y S (dist y))
    (hinv2 : ∀ y, ¬S y -> MIN g src y S (dist y))
    (hcross : ∀ a b, S a -> ¬S b -> Z_op_le (dist a) (dist b))
    (hx : ¬S x) (hz : ¬S z) (hstep : step_aux g e x z) :
    MIN g src z (Sets.union S (Sets.singleton x)) (Z_op_min (dist z) (Z_op_plus (dist x) (weight g e))) := by
  classical
  obtain ⟨d, hd⟩ := min_value_weight_epath_in_vset_exist g (weight_nonneg := weight_nonneg) x z S
  have hf := floyd.floyd_warshall_step_spec (g_valid := g_valid)
    (non_neg_loop := non_neg_loop g (weight_nonneg := weight_nonneg)) S src z x (dist z) (dist x) d
    (hinv2 z hz) (hinv2 x hx) hd
  have hedge := option_minimum_bound hd [e] (is_epath_through_vset_single g x z e S hstep)
  rw [epath_weight_single] at hedge
  by_cases hn : d = none
  · have he : weight g e = none := (Z_op_none_le_iff _).mp (hn ▸ hedge)
    rw [hn, Z_op_plus_none_r, Z_op_min_none_r] at hf
    rw [he, Z_op_plus_none_r, Z_op_min_none_r]
    exact hf
  · obtain ⟨qs, hp, hw⟩ := option_minimum_witness hd hn
    cases qs with
    | nil =>
        have he := valid_epath_nil_inv g x z hp.1
        subst z
        exact (GraphLib.no_self_loop g e x g_valid hstep).elim
    | cons a qs =>
        cases qs with
        | nil =>
            have he := GraphLib.no_multiple_edge g a e x z g_valid (valid_epath_single_inv g x z a hp.1) hstep
            subst a
            rw [epath_weight_single] at hw
            simpa only [hw] using hf
        | cons b es =>
            have hb := through_visited_bound g (g_valid := g_valid) (weight_nonneg := weight_nonneg)
              x z S dist (fun y hy => (hinv1 y hy).2) (hinv2 z hz) hcross hx a b es hp
            rw [hw] at hb
            have he := Z_op_le_trans _ _ _ hb (Z_op_plus_mono _ _ _ _ (Z_op_le_refl (dist x)) hedge)
            rw [Z_op_le_min_l _ _ hb] at hf
            rw [Z_op_le_min_l _ _ he]
            exact hf

omit simple_graph in
theorem dijkstra_relax_edge_correct' (x z : V) (S : V -> Prop) (dist : V -> Option Int)
    (hinv1 : ∀ y, S y -> min_value_weight_epath (P := P) g src y (dist y) ∧ MIN g src y S (dist y))
    (hinv2 : ∀ y, ¬S y -> MIN g src y S (dist y))
    (hcross : ∀ a b, S a -> ¬S b -> Z_op_le (dist a) (dist b))
    (hx : ¬S x) (hz : ¬S z) (hnostep : ¬∃ e, step_aux g e x z) :
    MIN g src z (Sets.union S (Sets.singleton x)) (dist z) := by
  classical
  obtain ⟨d, hd⟩ := min_value_weight_epath_in_vset_exist g (weight_nonneg := weight_nonneg) x z S
  have hf := floyd.floyd_warshall_step_spec (g_valid := g_valid)
    (non_neg_loop := non_neg_loop g (weight_nonneg := weight_nonneg)) S src z x (dist z) (dist x) d
    (hinv2 z hz) (hinv2 x hx) hd
  by_cases hn : d = none
  · simpa only [hn, Z_op_plus_none_r, Z_op_min_none_r] using hf
  · obtain ⟨qs, hp, hw⟩ := option_minimum_witness hd hn
    cases qs with
    | nil =>
        have he := valid_epath_nil_inv g x z hp.1
        subst z
        rw [← hw, epath_weight_nil, Z_op_plus_O_r, Z_op_le_min_l _ _ (Z_op_le_refl _)] at hf
        exact hf
    | cons a qs =>
        cases qs with
        | nil => exact (hnostep ⟨a, valid_epath_single_inv g x z a hp.1⟩).elim
        | cons b es =>
            have hb := through_visited_bound g (g_valid := g_valid) (weight_nonneg := weight_nonneg)
              x z S dist (fun y hy => (hinv1 y hy).2) (hinv2 z hz) hcross hx a b es hp
            rw [hw] at hb
            simpa only [Z_op_le_min_l _ _ hb] using hf
end Relax

end GraphLib.examples.dijkstra
