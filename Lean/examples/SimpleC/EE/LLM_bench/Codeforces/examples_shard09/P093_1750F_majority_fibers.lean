import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_prefix
namespace CF09P093
open AUXLib

theorem filter_flat_binary_length (f:List Int → Bool) (xs:List (List Int)) :
    ((xs.flatMap (fun s => [0::s,1::s])).filter f).length=
    (xs.filter (fun s => f (0::s))).length+(xs.filter (fun s => f (1::s))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.filter_cons]
    cases h0:f (0::x) <;> cases h1:f (1::x) <;>
      simp only [h0,h1,Bool.false_eq_true,↓reduceIte,List.filter_nil,List.length_cons,List.length_nil] at * <;> omega

theorem count_prod (a b:Nat) (pp pt:List Int → Bool) :
    ((all_strings (a+b)).filter (fun s => pp (s.take a) && pt (s.drop a))).length=
    ((all_strings a).filter pp).length*((all_strings b).filter pt).length := by
  induction a generalizing pp with
  | zero =>
    simp only [Nat.zero_add,List.take_zero,List.drop_zero]
    change ((all_strings b).filter (fun s => pp [] && pt s)).length=
      ([[]].filter pp).length*((all_strings b).filter pt).length
    cases hp:pp [] <;> simp only [hp,Bool.true_and,Bool.false_and,List.filter_cons,List.filter_nil,
      Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,Nat.zero_add,Nat.zero_mul,Nat.one_mul,List.filter_false]
  | succ a ih =>
    have he:a+1+b=(a+b)+1:=by omega
    rw [he,all_strings_succ,filter_flat_binary_length]
    simp only [List.take_succ_cons,List.drop_succ_cons]
    rw [ih (fun s => pp (0::s)),ih (fun s => pp (1::s)),all_strings_succ,filter_flat_binary_length,Nat.add_mul]

theorem fiber_predicate (s:List Int) (j:Nat) (hs:binary s) (hj:1≤j) (hlen:j<s.length) :
    (s.getD 0 0=1 ∧ stop_len s=j) ↔
    Rated (s.take j) ∧ stop_len (all_ones j++s.drop j)=j := by
  have hp:=binary_take s j hs
  have ht:=binary_drop s j hs
  have hpl:(s.take j).length=j:=by rw [List.length_take,Nat.min_eq_left (by omega)]
  have hcrux (hr:Rated (s.take j)) : stop_len s=stop_len (all_ones j++s.drop j) := by
    have hh:=rated_prefix_is_block hp ht hr
    rw [hpl,List.take_append_drop] at hh
    exact hh
  constructor
  · rintro ⟨hz,hlen'⟩
    obtain ⟨hsl,hsb,hsd⟩:=saturate_props hs
    have hzero:(saturate s).getD j 0=0:=by
      have hh:=ones_prefix_stop (saturate s)
      change ones_prefix (saturate s)=j at hlen'
      rw [hlen'] at hh
      rcases binary_nth hsb j with he | he
      · exact he
      · contradiction
    have hr:Rated (s.take j):=by
      apply chain_rated (chain_take (chain_saturate_fuel s.length s) hs j hlen hzero)
      change Forall (fun x => x=1) ((saturate s).take j)
      have hh:=ones_prefix_firstn (saturate s)
      change ones_prefix (saturate s)=j at hlen'
      rw [hlen'] at hh
      rw [hh]
      exact forall_one_repeat _
    exact ⟨hr,(hcrux hr).symm.trans hlen'⟩
  · rintro ⟨hr,hstop⟩
    have hh:=rated_head hp hr (by omega)
    have hz:s.getD 0 0=1:=by
      simpa only [List.getD,List.getElem?_take_of_lt (show 0<j by omega)] using hh
    exact ⟨hz,(hcrux hr).trans hstop⟩

theorem fiber_count (i j:Nat) (hj:1≤j) (hji:j<i) :
    count_stop i j=count_rated j*cntW (i-j) j := by
  have hi:i=j+(i-j):=by omega
  have he:((all_strings i).filter (fun s => decide (s.getD 0 0=1) && decide (stop_len s=j)))=
      ((all_strings i).filter (fun s => rated_bool (s.take j) && decide (stop_len (all_ones j++s.drop j)=j))) := by
    apply List.filter_congr
    intro s hs
    obtain ⟨hl,hb⟩:=(in_all_strings i s).mp hs
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,←rated_dec_correct (binary_take s j hb)]
    exact fiber_predicate s j hb hj (by omega)
  unfold count_stop count_rated cntW
  rw [he]
  conv_lhs => rw [hi]
  have hc:=count_prod j (i-j) rated_bool (fun t => decide (stop_len (all_ones j++t)=j))
  simpa only [Nat.cast_mul] using congrArg (fun n:Nat => (n:Int)) hc
end CF09P093
