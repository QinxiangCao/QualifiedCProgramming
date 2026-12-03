import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_lib
namespace CF09P093
open AUXLib

def all_ones (n:Nat) : List Int := List.replicate n 1
def window (s:List Int) (i j:Nat) : List Int := (s.drop i).take (j+1-i)
def mergeable (s:List Int) (i j:Nat) : Bool :=
  let w:=((j+1-i:Nat):Int)
  let ones:=(window s i j).foldr (·+·) 0
  decide (i<j) && decide (s.getD i 0=1) && decide (s.getD j 0=1) && decide (w≤2*ones) && decide (ones<w)
def fill_from (k i j:Nat) : List Int → List Int
  | [] => []
  | x::xs => (if i≤k ∧ k≤j then 1 else x)::fill_from (k+1) i j xs
def fill (s:List Int) (i j:Nat) : List Int := fill_from 0 i j s
def pairs (n:Nat) : List (Nat×Nat) := (List.range n).flatMap (fun i => (List.range n).map (fun j => (i,j)))
def one_step (s:List Int) : Option (List Int) :=
  match (pairs s.length).filter (fun p => mergeable s p.1 p.2) with
  | [] => none
  | p::_ => some (fill s p.1 p.2)
def saturate_fuel : Nat → List Int → List Int
  | 0,s => s
  | k+1,s => match one_step s with
    | some s' => saturate_fuel k s'
    | none => s
def saturate (s:List Int) : List Int := saturate_fuel s.length s
def rated_bool (s:List Int) : Bool := decide (saturate s=all_ones s.length)
def all_strings (n:Nat) : List (List Int) :=
  (List.range n).foldr (fun _ acc => acc.flatMap (fun s => [0::s,1::s])) [[]]
def count_rated (n:Nat) : Int := ((all_strings n).filter rated_bool).length
def binary (s:List Int) : Prop := Forall (fun x => x=0 ∨ x=1) s
def ones_count (s:List Int) : Int := s.foldr (·+·) 0
def dom (s t:List Int) : Prop := ∀k:Nat,s.getD k 0=1 → t.getD k 0=1

theorem dom_refl (s:List Int) : dom s s := fun _ h => h
theorem dom_trans {s t u:List Int} (h1:dom s t) (h2:dom t u) : dom s u := fun k h => h2 k (h1 k h)
theorem nth_one_lt {s:List Int} {k:Nat} (h:s.getD k 0=1) : k<s.length := by
  by_contra hn
  have he:s[k]?=none:=List.getElem?_eq_none (by omega)
  simp only [List.getD,he,Option.getD_none] at h
  omega

theorem binary_nth {s:List Int} (hb:binary s) (k:Nat) : s.getD k 0=0 ∨ s.getD k 0=1 := by
  induction hb generalizing k with
  | nil => exact Or.inl (by simp only [List.getD_nil])
  | cons hx hs ih =>
    cases k with
    | zero => simpa only [List.getD_cons_zero] using hx
    | succ k => simpa only [List.getD_cons_succ] using ih k

theorem nth_binary (s:List Int) (h:∀k:Nat,k<s.length → s.getD k 0=0 ∨ s.getD k 0=1) : binary s := by
  induction s with
  | nil => exact Forall.nil
  | cons x xs ih =>
    refine Forall.cons (h 0 (by simp only [List.length_cons]; omega)) ?_
    apply ih
    intro k hk
    exact h (k+1) (by simp only [List.length_cons]; omega)

theorem ones_count_nonnegative {s:List Int} (hb:binary s) : 0≤ones_count s := by
  induction hb with
  | nil => exact le_refl _
  | cons hx hs ih =>
    change 0≤_+_
    unfold ones_count at ih
    rcases hx with rfl | rfl <;> omega

theorem ones_count_repeat1 (n:Nat) : ones_count (List.replicate n 1)=(n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,ones_count,List.foldr_cons,Nat.cast_succ] at *
    omega

theorem binary_repeat1 (n:Nat) : binary (List.replicate n 1) := by
  induction n with
  | zero => exact Forall.nil
  | succ n ih => exact Forall.cons (Or.inr rfl) ih

theorem fill_from_length (s:List Int) (k i j:Nat) : (fill_from k i j s).length=s.length := by
  induction s generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [fill_from,List.length_cons,ih]
theorem fill_length (s:List Int) (i j:Nat) : (fill s i j).length=s.length := fill_from_length s 0 i j
end CF09P093
