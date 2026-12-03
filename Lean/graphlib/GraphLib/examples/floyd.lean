import GraphLib.reachable.epath
import GraphLib.reachable.Zweight
import GraphLib.Lean.OptionMinimum

namespace GraphLib.examples.floyd
open AUXLib MaxMinLib GraphLib.LeanSupport
universe u v w p

section floyd
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [step_aux_unique : StepUniqueDirected G V E] {g : G} {g_valid : gvalid g}
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [ew : EdgeWeight G E]
  {non_neg_loop : ∀ x es, valid_epath (P := P) g x es x -> Z_op_le (some 0) (epath_weight g es)}

local notation "TH" => is_epath_through_vset (P := P)
local notation "MIN" => min_value_weight_epath_in_vset (P := P)
local notation "W" => epath_weight g

include g_valid non_neg_loop

theorem floyd_warshall_update_start (S : V -> Prop) (k z : V) (d_kv : Option Int) :
    MIN g k z S d_kv ↔ MIN g k z (Sets.union S (Sets.singleton k)) d_kv := by
  have grow : ∀ es, TH g k es z S -> TH g k es z (Sets.union S (Sets.singleton k)) :=
    fun es hp => is_epath_through_vset_subset g k es z _ _ hp (fun _ h => Or.inl h)
  have shrink : ∀ es, TH g k es z (Sets.union S (Sets.singleton k)) ->
      ∃ qs, TH g k qs z S ∧ Z_op_le (W qs) (W es) := by
    intro es hp
    rcases is_epath_through_vset_split (g_valid := g_valid) k es z S k hp with hp | ⟨pre, mid, suf, hpre, hsuf, hmid, rfl⟩
    · exact ⟨es, hp, Z_op_le_refl _⟩
    · refine ⟨suf, hsuf, ?_⟩
      rw [epath_weight_app_assoc, epath_weight_app_assoc]
      have h := Z_op_plus_mono _ _ _ _ (non_neg_loop k pre hpre.1)
        (Z_op_plus_mono _ _ _ _ (non_neg_loop k mid hmid.1) (Z_op_le_refl (W suf)))
      simpa only [Z_op_plus_O_l] using h
  constructor <;> intro h
  · exact min_default_eq_forward Z_op_le W W _ _ none d_kv h
      (fun es hp => ⟨es, grow es hp, Z_op_le_refl _⟩) shrink
  · exact min_default_eq_forward Z_op_le W W _ _ none d_kv h shrink
      (fun es hp => ⟨es, grow es hp, Z_op_le_refl _⟩)

theorem floyd_warshall_update_end (S : V -> Prop) (x k : V) (d_uk : Option Int) :
    MIN g x k S d_uk ↔ MIN g x k (Sets.union S (Sets.singleton k)) d_uk := by
  have grow : ∀ es, TH g x es k S -> TH g x es k (Sets.union S (Sets.singleton k)) :=
    fun es hp => is_epath_through_vset_subset g x es k _ _ hp (fun _ h => Or.inl h)
  have shrink : ∀ es, TH g x es k (Sets.union S (Sets.singleton k)) ->
      ∃ qs, TH g x qs k S ∧ Z_op_le (W qs) (W es) := by
    intro es hp
    rcases is_epath_through_vset_split (g_valid := g_valid) x es k S k hp with hp | ⟨pre, mid, suf, hpre, hsuf, hmid, rfl⟩
    · exact ⟨es, hp, Z_op_le_refl _⟩
    · refine ⟨pre, hpre, ?_⟩
      rw [epath_weight_app_assoc, epath_weight_app_assoc]
      have h := Z_op_plus_mono _ _ _ _ (Z_op_le_refl (W pre))
        (Z_op_plus_mono _ _ _ _ (non_neg_loop k mid hmid.1) (non_neg_loop k suf hsuf.1))
      simpa only [Z_op_plus_O_l, Z_op_plus_O_r] using h
  constructor <;> intro h
  · exact min_default_eq_forward Z_op_le W W _ _ none d_uk h
      (fun es hp => ⟨es, grow es hp, Z_op_le_refl _⟩) shrink
  · exact min_default_eq_forward Z_op_le W W _ _ none d_uk h shrink
      (fun es hp => ⟨es, grow es hp, Z_op_le_refl _⟩)

theorem floyd_warshall_step_spec (S : V -> Prop) (x z k : V) (d_uvS d_ukS d_kvS : Option Int)
    (h_uvS : MIN g x z S d_uvS) (h_ukS : MIN g x k S d_ukS) (h_kvS : MIN g k z S d_kvS) :
    MIN g x z (Sets.union S (Sets.singleton k)) (Z_op_min d_uvS (Z_op_plus d_ukS d_kvS)) := by
  apply option_minimum_intro
  · intro es hp
    rcases is_epath_through_vset_split (g_valid := g_valid) x es z S k hp with hp | ⟨pre, mid, suf, hpre, hsuf, hmid, rfl⟩
    · exact Z_op_le_trans _ _ _ (Z_op_le_min_le_l _ _) (option_minimum_bound h_uvS es hp)
    · rw [epath_weight_app_assoc, epath_weight_app_assoc]
      apply Z_op_le_trans _ _ _ (Z_op_le_min_le_r _ _)
      apply Z_op_plus_mono _ _ _ _ (option_minimum_bound h_ukS pre hpre)
      have h := Z_op_plus_mono _ _ _ _ (non_neg_loop k mid hmid.1)
        (option_minimum_bound h_kvS suf hsuf)
      simpa only [Z_op_plus_O_l] using h
  · intro hn
    rcases Z_op_le_ge_cases d_uvS (Z_op_plus d_ukS d_kvS) with hl | hr
    · have he := Z_op_le_min_l _ _ hl
      obtain ⟨es, hp, hw⟩ := option_minimum_witness h_uvS (fun h => hn (he.trans h))
      exact ⟨es, is_epath_through_vset_subset g x es z _ _ hp (fun _ h => Or.inl h), hw.trans he.symm⟩
    · have he := Z_op_le_min_r _ _ hr
      have hsum : Z_op_plus d_ukS d_kvS ≠ none := fun h => hn (he.trans h)
      have hleft : d_ukS ≠ none := by intro h; apply hsum; rw [h, Z_op_plus_comm, Z_op_plus_none_r]
      have hright : d_kvS ≠ none := by intro h; apply hsum; rw [h, Z_op_plus_none_r]
      obtain ⟨pre, hp, hw⟩ := option_minimum_witness h_ukS hleft
      obtain ⟨suf, hs, hv⟩ := option_minimum_witness h_kvS hright
      refine ⟨pre ++ suf, is_epath_through_vset_union (g_valid := g_valid) x pre k suf z S hp hs, ?_⟩
      rw [epath_weight_app_assoc, hw, hv, he]

end floyd
end GraphLib.examples.floyd
