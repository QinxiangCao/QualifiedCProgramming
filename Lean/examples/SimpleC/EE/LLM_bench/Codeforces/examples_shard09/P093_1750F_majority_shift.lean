import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_prefix
namespace CF09P093
open AUXLib

theorem ones_count_app (a b:List Int) : ones_count (a++b)=ones_count a+ones_count b := by
  induction a with
  | nil => simp only [List.nil_append,ones_count,List.foldr_nil,Int.zero_add]
  | cons x xs ih =>
    change x+ones_count (xs++b)=(x+ones_count xs)+ones_count b
    rw [ih,add_assoc]

theorem ones_count_repeat0 (n:Nat) : ones_count (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change 0+ones_count (List.replicate n 0)=0; omega

theorem binary_repeat0 (n:Nat) : binary (List.replicate n 0) := by
  induction n with
  | zero => exact Forall.nil
  | succ n ih => exact Forall.cons (Or.inl rfl) ih

theorem nth_app_right (p a:List Int) (k:Nat) : (p++a).getD (p.length+k) 0=a.getD k 0 := by
  induction p with
  | nil => simp only [List.nil_append,List.length_nil,Nat.zero_add]
  | cons x xs ih =>
    have he:(x::xs).length+k=(xs.length+k)+1:=by simp only [List.length_cons]; omega
    rw [he,List.cons_append,List.getD_cons_succ]
    exact ih

theorem nth_app_left (p a:List Int) (k:Nat) (hk:k<p.length) : (p++a).getD k 0=p.getD k 0 := by
  simp only [List.getD,List.getElem?_append_left hk]

theorem window_app_shift (p a:List Int) (i k:Nat) : window (p++a) (p.length+i) (p.length+k)=window a i k := by
  unfold window
  have he:p.length+k+1-(p.length+i)=k+1-i:=by omega
  rw [he,←List.drop_drop,List.drop_left]

theorem mergeable_app_shift (p a:List Int) (i k:Nat) :
    mergeable (p++a) (p.length+i) (p.length+k)=mergeable a i k := by
  unfold mergeable
  rw [nth_app_right,nth_app_right,window_app_shift]
  have hw:p.length+k+1-(p.length+i)=k+1-i:=by omega
  have hi:p.length+i<p.length+k ↔ i<k:=by omega
  simp only [hw,hi]

theorem fill_app_shift (p a:List Int) (i k:Nat) :
    fill (p++a) (p.length+i) (p.length+k)=p++fill a i k := by
  apply list_ext_nth
  · simp only [fill_length,List.length_append]
  · intro n hn
    rw [fill_length,List.length_append] at hn
    rw [fill_nth _ _ _ n (by simp only [List.length_append]; exact hn)]
    by_cases hlt:n<p.length
    · rw [if_neg (by omega),nth_app_left p a n hlt,nth_app_left p (fill a i k) n hlt]
    · have he:n=p.length+(n-p.length):=by omega
      rw [he,nth_app_right,nth_app_right,fill_nth a i k (n-p.length) (by omega)]
      by_cases h:i≤n-p.length ∧ n-p.length≤k
      · rw [if_pos h,if_pos (by omega)]
      · rw [if_neg h,if_neg (by omega)]

theorem one_step_none_intro (s:List Int)
    (h:∀i j:Nat,i<s.length → j<s.length → mergeable s i j=false) : one_step s=none := by
  cases he:one_step s with
  | none => rfl
  | some t =>
    obtain ⟨i,j,hm,hi,hj,ht⟩:=one_step_inv he
    rw [h i j hi hj] at hm
    contradiction

theorem chain_snoc {a b c:List Int} (hc:Chain a b) (hs:SpreadStep b c) : Chain a c :=
  chain_trans hc (.step hs (.refl c))

theorem chain_app_fuel (k:Nat) (p a:List Int) : Chain (p++a) (p++saturate_fuel k a) := by
  induction k generalizing a with
  | zero => exact .refl _
  | succ k ih =>
    simp only [saturate_fuel]
    cases he:one_step a with
    | none => exact .refl _
    | some b =>
      obtain ⟨i,j,hm,hi,hj,rfl⟩:=one_step_inv he
      refine .step ?_ (ih _)
      rw [←fill_app_shift p a i j]
      apply mergeable_spreadstep (by simp only [List.length_append]; omega)
      rw [mergeable_app_shift]
      exact hm

theorem chain_nth_saturate {s t:List Int} (hs:binary s) (hc:Chain s t) {k:Nat} (ht:t.getD k 0=1) :
    (saturate s).getD k 0=1 := by
  obtain ⟨hl,hb,hd⟩:=saturate_props hs
  exact (chain_dom hc (saturate s) hb (saturate_fix hs) hl.symm hs hd).1 k ht
end CF09P093
