import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_blocked
namespace CF09P093
open AUXLib

def zpref : List Int → Nat
  | [] => 0
  | x::xs => if x=0 then zpref xs+1 else 0
def gcb (c:Int) (t:List Int) : Bool :=
  match t.drop (zpref t) with
  | [] => true
  | _::_ => decide ((stop_len (t.drop (zpref t)):Int)<(zpref t:Int)+c)

theorem zpref_le (s:List Int) : zpref s≤s.length := by
  induction s with
  | nil => exact le_refl _
  | cons x xs ih => simp only [zpref,List.length_cons]; split_ifs <;> omega
theorem zpref_firstn (s:List Int) : s.take (zpref s)=List.replicate (zpref s) 0 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx:x=0
    · subst x
      simp only [zpref,ite_true,List.take_succ_cons,List.replicate_succ]
      rw [ih]
    · simp only [zpref,if_neg hx,List.take_zero,List.replicate_zero]
theorem zpref_decomp (s:List Int) : s=List.replicate (zpref s) 0++s.drop (zpref s) := by
  rw [←zpref_firstn,List.take_append_drop]
theorem zpref_head {s:List Int} (hs:binary s) : s.drop (zpref s)=[] ∨ (s.drop (zpref s)).getD 0 0=1 := by
  induction hs with
  | nil => exact Or.inl rfl
  | @cons x xs hx hs ih =>
    by_cases he:x=0
    · simpa only [zpref,if_pos he,List.drop_succ_cons] using ih
    · exact Or.inr (by simp only [zpref,if_neg he,List.drop_zero,List.getD_cons_zero]; tauto)

theorem stop_len_zero_tail (j z:Nat) : stop_len (Tstr j z [])=j := by
  apply stop_len_blocked_gen j z (u:=[]) Forall.nil
  · change (Tstr j z []).getD j 0≠1
    by_cases hz:z=0
    · subst z
      simp only [Tstr,List.replicate_zero,List.nil_append,List.append_nil,List.getD,
        List.getElem?_replicate,lt_self_iff_false,↓reduceIte,Option.getD_none]
      omega
    · rw [t_nth_mid j z [] j (by omega) (by omega)]
      omega
  · intro m hm
    change m<0 at hm
    omega

theorem criterion (j:Nat) (t:List Int) (hj:1≤j) (ht:binary t) :
    decide (stop_len (all_ones j++t)=j)=gcb (-(j:Int)) t := by
  let z:=zpref t
  let u:=t.drop z
  have hu:binary u:=binary_drop t z ht
  have hdec:all_ones j++t=Tstr j z u:=by
    change List.replicate j 1++t=List.replicate j 1++(List.replicate z 0++u)
    rw [←zpref_decomp t]
  have hhead:u=[] ∨ u.getD 0 0=1:=zpref_head ht
  unfold gcb
  change decide (stop_len (all_ones j++t)=j)=(match (generalizing := false) u with | [] => true | _::_ => decide ((stop_len u:Int)<(z:Int)+(-(j:Int))))
  rw [hdec]
  cases he:u with
  | nil =>
    simp only [stop_len_zero_tail,decide_true]
  | cons x xs =>
    have hu0:(x::xs).getD 0 0=1:=by rw [he] at hhead; rcases hhead with h | h; contradiction; exact h
    have hbin:binary (x::xs):=he ▸ hu
    by_cases hlt:(stop_len (x::xs):Int)<(z:Int)+(-(j:Int))
    · have hstop:stop_len (Tstr j z (x::xs))=j:=by
        apply stop_len_blocked_gen j z hbin
        · rw [t_nth_mid j z _ j (by omega) (by omega)]; omega
        · exact sat_key j z hbin (fun _ => hu0) (by omega)
      simp only [hstop,decide_true,if_pos hlt]
      exact (decide_eq_true_eq.mpr hlt).symm
    · have hne:stop_len (Tstr j z (x::xs))≠j:=by
        intro hstop
        have hn:=ones_prefix_stop (saturate (Tstr j z (x::xs)))
        change ones_prefix (saturate (Tstr j z (x::xs)))=j at hstop
        rw [hstop] at hn
        apply hn
        by_cases hz:z=0
        · rw [hz]
          apply (saturate_props (t_binary j 0 hbin)).2.2
          simpa only [Nat.add_zero] using t_nth_hi j 0 (x::xs) 0
            |>.trans hu0
        · exact unblockedB j z hbin hj (by omega) hu0 (by omega)
      rw [decide_eq_false hne,decide_eq_false hlt]
end CF09P093
