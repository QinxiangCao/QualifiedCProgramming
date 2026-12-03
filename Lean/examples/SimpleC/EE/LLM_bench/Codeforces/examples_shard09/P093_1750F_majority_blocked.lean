import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_blocks
namespace CF09P093
open AUXLib

theorem sat_key {u:List Int} (j z:Nat) (hu:binary u) (hzero:0<u.length → u.getD 0 0=1)
    (hlt:(j:Int)+(stop_len u:Int)<(z:Int)) (m:Nat) (hm:m<(saturate u).length)
    (hm1:(saturate u).getD m 0=1) :
    (j:Int)+2*ones_count ((saturate u).take (m+1))≤(z:Int)+(m:Int) := by
  let v:=saturate u
  let s:=ones_prefix v
  obtain ⟨hl,hb,hd⟩:=saturate_props hu
  have hv0:v.getD 0 0=1:=hd 0 (hzero (by omega))
  have hs1:1≤s:=by
    have hh:=ones_prefix_stop v
    by_contra hn
    have he:s=0:=by omega
    change v.getD s 0≠1 at hh
    rw [he] at hh
    exact hh hv0
  have hls:s=stop_len u:=rfl
  by_cases hms:m<s
  · have ht:v.take (m+1)=List.replicate (m+1) 1:=by
      calc
        v.take (m+1)=(v.take s).take (m+1) := by rw [List.take_take,Nat.min_eq_left (by omega)]
        _ = List.replicate (m+1) 1 := by
          rw [ones_prefix_firstn]
          simp only [all_ones,List.take_replicate,Nat.min_eq_left (show m+1≤ones_prefix v by change m+1≤s; omega)]
    change (j:Int)+2*ones_count (v.take (m+1))≤(z:Int)+(m:Int)
    rw [ht,ones_count_repeat1]
    omega
  · have hlen:(v.take (m+1)).length=m+1:=by rw [List.length_take,Nat.min_eq_left (by exact hm)]
    have hne:v.take (m+1)≠all_ones (v.take (m+1)).length:=by
      intro he
      have hh:=ones_prefix_stop v
      have hh':(v.take (m+1)).getD s 0≠1:=by
        simpa only [List.getD,List.getElem?_take_of_lt (show s<m+1 by omega)] using hh
      rw [he,hlen] at hh'
      simp only [all_ones,List.getD,List.getElem?_replicate,if_pos (show s<m+1 by omega),Option.getD_some] at hh'
      exact hh' rfl
    have hsum:=not_all_ones_sum (binary_take v (m+1) hb) hne
    rw [hlen] at hsum
    have hnone:=one_step_none_not_mergeable (saturate_fix hu) (show 0<(saturate u).length by omega) hm
    have htwice:2*ones_count (v.take (m+1))<(m+1:Nat):=by
      by_contra hn
      have hmerge:mergeable v 0 m=true:=(mergeable_iff v 0 m).mpr
        ⟨by omega,hv0,hm1,by simpa only [Nat.sub_zero] using (show ((m+1:Nat):Int)≤2*ones_count (v.take (m+1)) by omega),by simpa only [Nat.sub_zero] using hsum⟩
      rw [hnone] at hmerge
      contradiction
    change (j:Int)+2*ones_count (v.take (m+1))≤(z:Int)+(m:Int)
    omega

theorem stop_len_blocked_gen (j z:Nat) {u:List Int} (hu:binary u)
    (hnj:(Tstr j z (saturate u)).getD j 0≠1)
    (hkey:∀m:Nat,m<(saturate u).length → (saturate u).getD m 0=1 →
      (j:Int)+2*ones_count ((saturate u).take (m+1))≤(z:Int)+(m:Int)) : stop_len (Tstr j z u)=j := by
  obtain ⟨hl,hb,hd⟩:=saturate_props hu
  have hs:=t_binary j z hu
  have ht:=t_binary j z hb
  have hn:=blockedA j z (saturate u) hb (saturate_fix hu) hkey
  have hlen:(Tstr j z u).length=(Tstr j z (saturate u)).length:=by rw [t_length,t_length,hl]
  have hd':=(chain_dom (chain_saturate_fuel (Tstr j z u).length (Tstr j z u))
    (Tstr j z (saturate u)) ht hn hlen hs (t_dom j z hd)).1
  apply ones_prefix_eq
  · intro k hk
    exact (saturate_props hs).2.2 k (t_nth_lo j z u k hk)
  · intro hh
    exact hnj (hd' j hh)

theorem unblockedB (j z:Nat) {u:List Int} (hu:binary u) (hj:1≤j) (hz:1≤z)
    (hu0:u.getD 0 0=1) (hge:(z:Int)≤(j:Int)+(stop_len u:Int)) :
    (saturate (Tstr j z u)).getD j 0=1 := by
  let v:=saturate u
  let s:=ones_prefix v
  have hsl:s=stop_len u:=rfl
  have hs1:1≤s:=stop_len_pos hu hu0
  have hslen:s≤v.length:=ones_prefix_le v
  have hc:Chain (Tstr j z u) (Tstr j z v):=by
    unfold Tstr
    rw [←List.append_assoc,←List.append_assoc]
    exact chain_app_fuel u.length _ u
  let k:=j+z+(s-1)
  have hkl:k<(Tstr j z v).length:=by rw [t_length]; omega
  have hsum:ones_count (window (Tstr j z v) 0 k)=(j:Int)+(s:Int):=by
    rw [t_window_hi j z v 0 (s-1) (by omega),Nat.sub_zero,ones_count_app,ones_count_app,
      ones_count_repeat1,ones_count_repeat0]
    rw [show s-1+1=s by omega,ones_prefix_firstn]
    change (j:Int)+(0+ones_count (List.replicate s 1))=(j:Int)+(s:Int)
    rw [ones_count_repeat1,Int.zero_add]
  have hmerge:mergeable (Tstr j z v) 0 k=true:=by
    apply (mergeable_iff _ _ _).mpr
    refine ⟨by omega,t_nth_lo j z v 0 (by omega),?_,?_,?_⟩
    · rw [t_nth_hi]
      exact ones_prefix_ones v (s-1) (by omega)
    · rw [hsum]; omega
    · rw [hsum]; omega
  have hc':=chain_snoc hc (mergeable_spreadstep hkl hmerge)
  apply chain_nth_saturate (t_binary j z hu) hc'
  rw [fill_nth _ 0 k j (by rw [t_length]; omega),if_pos (by omega)]
end CF09P093
