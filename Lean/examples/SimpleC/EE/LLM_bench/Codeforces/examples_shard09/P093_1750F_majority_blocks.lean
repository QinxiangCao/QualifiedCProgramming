import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_shift
namespace CF09P093
open AUXLib

def Tstr (j z:Nat) (v:List Int) : List Int := List.replicate j 1++(List.replicate z 0++v)
theorem t_length (j z:Nat) (v:List Int) : (Tstr j z v).length=j+z+v.length := by
  simp only [Tstr,List.length_append,List.length_replicate,Nat.add_assoc]
theorem t_binary (j z:Nat) {v:List Int} (hv:binary v) : binary (Tstr j z v) :=
  binary_app (binary_repeat1 j) (binary_app (binary_repeat0 z) hv)
theorem t_nth_lo (j z:Nat) (v:List Int) (k:Nat) (hk:k<j) : (Tstr j z v).getD k 0=1 := by
  rw [Tstr,nth_app_left _ _ k (by simp only [List.length_replicate]; exact hk)]
  simp only [List.getD,List.getElem?_replicate,if_pos hk,Option.getD_some]
theorem t_nth_mid (j z:Nat) (v:List Int) (k:Nat) (hj:j≤k) (hz:k<j+z) : (Tstr j z v).getD k 0=0 := by
  have hk:k=(List.replicate j (1:Int)).length+(k-j):=by simp only [List.length_replicate]; omega
  rw [Tstr,hk,nth_app_right,nth_app_left _ _ (k-j) (by simp only [List.length_replicate]; omega)]
  simp only [List.getD,List.getElem?_replicate,if_pos (show k-j<z by omega),Option.getD_some]
theorem t_nth_hi (j z:Nat) (v:List Int) (k:Nat) : (Tstr j z v).getD (j+z+k) 0=v.getD k 0 := by
  have h1:j+z+k=(List.replicate j (1:Int)).length+(z+k):=by simp only [List.length_replicate]; omega
  have h2:z+k=(List.replicate z (0:Int)).length+k:=by simp only [List.length_replicate]
  rw [Tstr,h1,nth_app_right,h2,nth_app_right]
theorem t_drop (j z:Nat) (v:List Int) (i:Nat) (hi:i≤j) :
    (Tstr j z v).drop i=List.replicate (j-i) 1++(List.replicate z 0++v) := by
  simp only [Tstr,List.drop_append,List.length_replicate,List.drop_replicate,
    Nat.sub_eq_zero_of_le hi,Nat.sub_zero,Nat.zero_sub,List.drop_zero]
theorem t_window_lo (j z:Nat) (v:List Int) (i k:Nat) (hi:i≤j) (hk:k<j) :
    window (Tstr j z v) i k=List.replicate (k+1-i) 1 := by
  rw [window,t_drop j z v i hi,List.take_append_of_le_length (by simp only [List.length_replicate]; omega)]
  rw [List.take_replicate,Nat.min_eq_left (by omega)]
theorem t_window_hi (j z:Nat) (v:List Int) (i k:Nat) (hi:i≤j) :
    window (Tstr j z v) i (j+z+k)=List.replicate (j-i) 1++(List.replicate z 0++v.take (k+1)) := by
  rw [window,t_drop j z v i hi,List.take_append,List.length_replicate]
  rw [List.take_of_length_le (by simp only [List.length_replicate]; omega)]
  rw [List.take_append,List.length_replicate]
  rw [List.take_of_length_le (by simp only [List.length_replicate]; omega)]
  have he:j+z+k+1-i-(j-i)-z=k+1:=by omega
  rw [he]

theorem blockedA (j z:Nat) (v:List Int) (hv:binary v) (hn:one_step v=none)
    (hkey:∀m:Nat,m<v.length → v.getD m 0=1 → (j:Int)+2*ones_count (v.take (m+1))≤(z:Int)+(m:Int)) :
    one_step (Tstr j z v)=none := by
  apply one_step_none_intro
  intro i k hi hk
  rw [t_length] at hi hk
  cases he:mergeable (Tstr j z v) i k with
  | false => rfl
  | true =>
    obtain ⟨hik,hni,hnk,hge,hlt⟩:=(mergeable_iff _ _ _).mp he
    by_cases hij:i<j
    · by_cases hkj:k<j
      · rw [t_window_lo j z v i k (by omega) hkj,ones_count_repeat1] at hlt
        omega
      · by_cases hkz:k<j+z
        · rw [t_nth_mid j z v k (by omega) hkz] at hnk
          contradiction
        · have hke:k=j+z+(k-j-z):=by omega
          rw [hke,t_nth_hi] at hnk
          have hkey':=hkey (k-j-z) (by omega) hnk
          rw [hke,t_window_hi j z v i (k-j-z) (by omega),ones_count_app,ones_count_app,
            ones_count_repeat1,ones_count_repeat0] at hge
          omega
    · by_cases hiz:i<j+z
      · rw [t_nth_mid j z v i (by omega) hiz] at hni
        contradiction
      · have hp:(List.replicate j (1:Int)++List.replicate z 0).length=j+z:=by
          simp only [List.length_append,List.length_replicate]
        have hm:=mergeable_app_shift (List.replicate j 1++List.replicate z 0) v (i-j-z) (k-j-z)
        rw [hp,show j+z+(i-j-z)=i by omega,show j+z+(k-j-z)=k by omega] at hm
        rw [List.append_assoc] at hm
        change mergeable (Tstr j z v) i k=mergeable v (i-j-z) (k-j-z) at hm
        rw [hm,one_step_none_not_mergeable hn (by omega) (by omega)] at he
        contradiction

theorem t_dom (j z:Nat) {u v:List Int} (hd:dom u v) : dom (Tstr j z u) (Tstr j z v) := by
  intro k hk
  by_cases h1:k<j
  · exact t_nth_lo j z v k h1
  · by_cases h2:k<j+z
    · rw [t_nth_mid j z u k (by omega) h2] at hk
      contradiction
    · have he:k=j+z+(k-j-z):=by omega
      rw [he,t_nth_hi] at hk ⊢
      exact hd _ hk
end CF09P093
