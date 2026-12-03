import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_tail_count
namespace CF09P093
open AUXLib

theorem ssum_indicator (k n:Nat) (hk:1≤k) :
    Ssum (fun j => if k=j then 1 else 0) n=if k≤n then 1 else 0 := by
  induction n with
  | zero => change (0:Int)=_; rw [if_neg (by omega)]
  | succ n ih =>
    rw [ssum_succ,ih]
    split_ifs <;> omega

theorem fiber_cumul (p:List Int → Bool) (f:List Int → Nat) (n:Nat) (xs:List (List Int))
    (hpos:∀s,s∈xs → p s=true → 1≤f s) :
    Ssum (fun j => (((xs.filter (fun s => p s && decide (f s=j))).length):Int)) n=
    (((xs.filter (fun s => p s && decide (f s≤n))).length):Int) := by
  induction xs with
  | nil => exact ssum_zero n
  | cons x xs ih =>
    have htail:=ih (fun s hs => hpos s (List.mem_cons_of_mem x hs))
    cases hp:p x with
    | false =>
      simp only [List.filter_cons,hp,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      exact htail
    | true =>
      have hx:=hpos x List.mem_cons_self hp
      have he:Ssum (fun j => ((( (x::xs).filter (fun s => p s && decide (f s=j))).length):Int)) n=
          Ssum (fun j => (if f x=j then 1 else 0)+(((xs.filter (fun s => p s && decide (f s=j))).length):Int)) n:=by
        apply ssum_ext
        intro j hj1 hjn
        by_cases h:f x=j <;>
          simp only [List.filter_cons,hp,Bool.true_and,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
            List.length_cons,Nat.cast_add,Nat.cast_one] <;> omega
      rw [he,ssum_plus,htail,ssum_indicator (f x) n hx]
      by_cases h:f x≤n <;>
        simp only [List.filter_cons,hp,Bool.true_and,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
          List.length_cons,Nat.cast_add,Nat.cast_one] <;> omega

theorem stop_cumul (i t:Nat) : Ssum (fun j => count_stop i j) t=cntP i t := by
  apply fiber_cumul (fun s => decide (s.getD 0 0=1)) stop_len t (all_strings i)
  intro s hs hp
  exact stop_len_pos ((in_all_strings i s).mp hs).2 (of_decide_eq_true hp)

theorem ones_prefix_repeat1 (n:Nat) : ones_prefix (List.replicate n 1)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,ones_prefix,ite_true,ih]

theorem sat_all_ones_iff {s:List Int} (hs:binary s) :
    saturate s=all_ones s.length ↔ stop_len s=s.length := by
  constructor
  · intro h
    change ones_prefix (saturate s)=s.length
    rw [h]
    exact ones_prefix_repeat1 _
  · intro h
    have hl:=(saturate_props hs).1
    have ht:=ones_prefix_firstn (saturate s)
    change ones_prefix (saturate s)=s.length at h
    rw [h,←hl,List.take_length] at ht
    rw [hl] at ht
    exact ht

theorem stop_len_head {s:List Int} (hs:binary s) (h:1≤stop_len s) : s.getD 0 0=1 := by
  apply chain_head (chain_saturate_fuel s.length s)
  exact ones_prefix_ones (saturate s) 0 (by change 1≤ones_prefix (saturate s) at h; omega)

theorem rated_eq_stop (i:Nat) (hi:1≤i) : count_rated i=count_stop i i := by
  unfold count_rated count_stop
  congr 2
  apply List.filter_congr
  intro s hs
  obtain ⟨hl,hb⟩:=(in_all_strings i s).mp hs
  apply Bool.eq_iff_iff.mpr
  simp only [rated_bool,decide_eq_true_eq,Bool.and_eq_true]
  rw [sat_all_ones_iff hb,hl]
  constructor
  · intro h
    exact ⟨stop_len_head hb (by omega),h⟩
  · exact fun h => h.2

theorem partition_pow (i:Nat) (hi:1≤i) :
    (2:Int)^(i-1)=count_rated i+Ssum (fun j => count_stop i j) (i-1) := by
  cases i with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel,rated_eq_stop (n+1) hi,add_comm,←ssum_succ,stop_cumul]
    exact (cntP_full (n+1) (n+1) hi (by omega)).symm
end CF09P093
