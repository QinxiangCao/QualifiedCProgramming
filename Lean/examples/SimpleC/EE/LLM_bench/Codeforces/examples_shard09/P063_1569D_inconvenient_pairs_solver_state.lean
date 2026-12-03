import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_classify_state
namespace CF09P063
open AUXLib
noncomputable section

theorem strip_negative {l:List Int} {v r:Int} (hs:StripIndex l v r) (hr:r<0) : r= -1 ∧ v∈l := by
  rcases hs with hs | hs
  · exact hs
  · omega

theorem classify_vertical {xs ys:List Int} {people:List (Int×Int)} {p g k:Int} {vg vk hg hk:List Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (hs:StripIndex ys (Znth p people (0,0)).2 g) (hg':0≤g) (hk':k=(Znth p people (0,0)).1)
    (hen:ClassifiedPrefix xs ys people p vg vk hg hk)
    (hc:ClassifiedCountsCorrect xs ys people p vg vk hg hk) :
    ClassifiedPrefix xs ys people (p+1) (vg++[g]) (vk++[k]) hg hk ∧
    ClassifiedCountsCorrect xs ys people (p+1) (vg++[g]) (vk++[k]) hg hk := by
  have he:VerticalEntry xs ys (Znth p people (0,0)) g k:=⟨hs,hg',hk'⟩
  have hn:∀a b,¬HorizontalEntry xs ys (Znth p people (0,0)) a b := by
    intro a b hh
    exact strip_not_minus_one hpre.2.2.1 hg' hs hh.1
  exact ⟨⟨enumeration_append hen.1 hp.1 he,enumeration_skip hen.2 hn⟩,
    classified_vertical_extend hpre hp hen hc he⟩

theorem classify_horizontal {xs ys:List Int} {people:List (Int×Int)} {p g k:Int} {vg vk hg hk:List Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (hys:StripIndex ys (Znth p people (0,0)).2 (-1))
    (hxs:StripIndex xs (Znth p people (0,0)).1 g) (hg':0≤g) (hk':k=(Znth p people (0,0)).2)
    (hen:ClassifiedPrefix xs ys people p vg vk hg hk)
    (hc:ClassifiedCountsCorrect xs ys people p vg vk hg hk) :
    ClassifiedPrefix xs ys people (p+1) vg vk (hg++[g]) (hk++[k]) ∧
    ClassifiedCountsCorrect xs ys people (p+1) vg vk (hg++[g]) (hk++[k]) := by
  have he:HorizontalEntry xs ys (Znth p people (0,0)) g k:=⟨hys,hxs,hg',hk'⟩
  have hn:∀a b,¬VerticalEntry xs ys (Znth p people (0,0)) a b := by
    intro a b hv
    exact strip_not_minus_one hpre.2.2.1 hv.2.1 hv.1 hys
  exact ⟨⟨enumeration_skip hen.1 hn,enumeration_append hen.2 hp.1 he⟩,
    classified_horizontal_extend hpre hp hen hc he⟩

theorem classify_intersection {xs ys:List Int} {people:List (Int×Int)} {p:Int} {vg vk hg hk:List Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (hys:StripIndex ys (Znth p people (0,0)).2 (-1))
    (hxs:StripIndex xs (Znth p people (0,0)).1 (-1))
    (hen:ClassifiedPrefix xs ys people p vg vk hg hk)
    (hc:ClassifiedCountsCorrect xs ys people p vg vk hg hk) :
    ClassifiedPrefix xs ys people (p+1) vg vk hg hk ∧
    ClassifiedCountsCorrect xs ys people (p+1) vg vk hg hk := by
  have hnv:∀a b,¬VerticalEntry xs ys (Znth p people (0,0)) a b := by
    intro a b hv
    exact strip_not_minus_one hpre.2.2.1 hv.2.1 hv.1 hys
  have hnh:∀a b,¬HorizontalEntry xs ys (Znth p people (0,0)) a b := by
    intro a b hh
    exact strip_not_minus_one hpre.2.1 hh.2.2.1 hh.2.1 hxs
  exact ⟨⟨enumeration_skip hen.1 hnv,enumeration_skip hen.2 hnh⟩,
    classified_intersection_extend hpre hp hc (strip_negative hxs (by omega)).2 (strip_negative hys (by omega)).2⟩
end
end CF09P063
