import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_blocks
import Mathlib.Data.List.FinRange

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem lift_map_permutation {α β : Type} (f : α → β) (ys : List β) :
    ∀ xs : List α, (xs.map f).Perm ys → ∃ zs, xs.Perm zs ∧ zs.map f=ys := by
  induction ys with
  | nil =>
    intro xs hp
    have hl := hp.length_eq
    simp only [List.length_map,List.length_nil] at hl
    have he : xs=[] := List.length_eq_zero_iff.mp hl
    subst xs
    exact ⟨[],List.Perm.refl [],rfl⟩
  | cons y ys ih =>
    intro xs hp
    have hy : y ∈ xs.map f := hp.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨x,hx,hfx⟩ := List.mem_map.mp hy
    have hp1 : xs.Perm (x::xs.erase x) := List.perm_cons_erase hx
    have ht : ((xs.erase x).map f).Perm ys := by
      have hh := (hp1.map f).symm.trans hp
      simp only [List.map_cons,hfx] at hh
      exact List.Perm.cons_inv hh
    obtain ⟨zs,hzs,hmap⟩ := ih (xs.erase x) ht
    refine ⟨x::zs,hp1.trans (hzs.cons x),?_⟩
    simp only [List.map_cons,hmap,hfx]

theorem nth_nat_read (xs : List Int) (i : Fin xs.length) : Znth (i.val : Int) xs 0=xs[i.val] := by
  change xs.getD i.val 0=xs[i.val]
  rw [List.getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]

theorem canonical_block_list_complete {a lengths : List Int} {limit : Int}
    (hc : CanonicalInteriorOneRunPrefix a limit lengths) :
    ∃ blocks : List (Int × Int), blocks.map (fun b => b.2-b.1)=lengths ∧
      (blocks.map Prod.fst).Nodup ∧
      (∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) ∧
      (∀ lo hi, InteriorOneBlock a lo hi → hi ≤ limit → (lo,hi) ∈ blocks) := by
  obtain ⟨starts,hl,hm,hb,hcomplete⟩ := hc
  let f : Fin lengths.length → Int × Int := fun i =>
    (Znth (i.val : Int) starts 0,Znth (i.val : Int) starts 0+Znth (i.val : Int) lengths 0)
  let blocks := List.ofFn f
  have hr : ∀ i : Fin lengths.length, 0 ≤ (i.val : Int) ∧ (i.val : Int) < Zlength lengths := by
    intro i
    change 0 ≤ (i.val : Int) ∧ (i.val : Int) < (lengths.length : Int)
    exact ⟨by omega,by exact_mod_cast i.isLt⟩
  refine ⟨blocks,?_,?_,?_,?_⟩
  · change (List.ofFn f).map (fun b => b.2-b.1)=lengths
    rw [List.map_ofFn]
    have he : (fun i : Fin lengths.length => (f i).2-(f i).1)=(fun i => lengths[i.val]) := by
      funext i
      dsimp only [f]
      rw [add_sub_cancel_left,nth_nat_read]
    change List.ofFn (fun i : Fin lengths.length => (f i).2-(f i).1)=lengths
    rw [he,List.ofFn_getElem]
  · change ((List.ofFn f).map Prod.fst).Nodup
    rw [List.map_ofFn]
    apply List.nodup_ofFn_ofInjective
    intro i j he
    change Znth (i.val : Int) starts 0=Znth (j.val : Int) starts 0 at he
    apply Fin.ext
    by_contra hn
    have hi := hr i
    have hj := hr j
    by_cases hlt : i.val < j.val
    · have hh := hm (i.val : Int) (j.val : Int) hi.1 (by omega) (by omega)
      omega
    · have hh := hm (j.val : Int) (i.val : Int) hj.1 (by omega) (by omega)
      omega
  · intro b hb'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb'
    exact (hb (i.val : Int) (hr i)).1

  · intro lo hi hblock hlimit
    obtain ⟨q,hq,hstart,hlen⟩ := hcomplete lo hi hblock hlimit
    have hqn : q.toNat < lengths.length := by change 0 ≤ q ∧ q < (lengths.length : Int) at hq; omega
    let qi : Fin lengths.length := ⟨q.toNat,hqn⟩
    have hcast : (qi.val : Int)=q := by dsimp only [qi]; omega
    apply List.mem_ofFn.mpr
    refine ⟨qi,?_⟩
    change (Znth (qi.val : Int) starts 0,Znth (qi.val : Int) starts 0+Znth (qi.val : Int) lengths 0)=(lo,hi)
    rw [hcast,hstart,hlen]
    congr 1
    omega

theorem canonical_block_list {a lengths : List Int} {limit : Int}
    (hc : CanonicalInteriorOneRunPrefix a limit lengths) :
    ∃ blocks : List (Int × Int), blocks.map (fun b => b.2-b.1)=lengths ∧
      (blocks.map Prod.fst).Nodup ∧ (∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) := by
  obtain ⟨blocks,hmap,hnd,hv,hc⟩ := canonical_block_list_complete hc
  exact ⟨blocks,hmap,hnd,hv⟩

theorem canonical_ordered_blocks {a lengths sorted : List Int} {limit : Int}
    (hc : CanonicalInteriorOneRunPrefix a limit lengths) (hp : Permutation lengths sorted) :
    ∃ blocks : List (Int × Int), blocks.map (fun b => b.2-b.1)=sorted ∧
      (blocks.map Prod.fst).Nodup ∧ (∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) := by
  obtain ⟨blocks,hmap,hnd,hvalid⟩ := canonical_block_list hc
  obtain ⟨ordered,hperm,homap⟩ := lift_map_permutation (fun b : Int × Int => b.2-b.1) sorted blocks (by rw [hmap]; exact hp)
  refine ⟨ordered,homap,(hperm.map Prod.fst).nodup_iff.mp hnd,?_⟩
  intro b hb
  exact hvalid b (hperm.mem_iff.mpr hb)

theorem canonical_ordered_blocks_complete {a lengths sorted : List Int} {limit : Int}
    (hc : CanonicalInteriorOneRunPrefix a limit lengths) (hp : Permutation lengths sorted) :
    ∃ blocks : List (Int × Int), blocks.map (fun b => b.2-b.1)=sorted ∧
      (blocks.map Prod.fst).Nodup ∧ (∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) ∧
      (∀ lo hi, InteriorOneBlock a lo hi → hi ≤ limit → (lo,hi) ∈ blocks) := by
  obtain ⟨blocks,hmap,hnd,hvalid,hcomplete⟩ := canonical_block_list_complete hc
  obtain ⟨ordered,hperm,homap⟩ := lift_map_permutation (fun b : Int × Int => b.2-b.1) sorted blocks (by rw [hmap]; exact hp)
  refine ⟨ordered,homap,(hperm.map Prod.fst).nodup_iff.mp hnd,?_,?_⟩
  · intro b hb
    exact hvalid b (hperm.mem_iff.mpr hb)
  · intro lo hi hb hh
    exact hperm.mem_iff.mp (hcomplete lo hi hb hh)

end
end CF00P089
