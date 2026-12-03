import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_rated
namespace CF09P093
open AUXLib

def ones_prefix : List Int → Nat
  | [] => 0
  | x::xs => if x=1 then ones_prefix xs+1 else 0
def stop_len (s:List Int) : Nat := ones_prefix (saturate s)
def cntW (d j:Nat) : Int := ((all_strings d).filter (fun t => decide (stop_len (all_ones j++t)=j))).length
def count_stop (i j:Nat) : Int := ((all_strings i).filter (fun s => decide (s.getD 0 0=1) && decide (stop_len s=j))).length
def cntP (l t:Nat) : Int := ((all_strings l).filter (fun s => decide (s.getD 0 0=1) && decide (stop_len s≤t))).length
def cntQ (d:Nat) : Int := ((List.range' 1 d).map (fun l => if d-l<l then cntP l (d-l) else 0)).foldr (·+·) 0
def Lmax_of (d j:Nat) : Int := (d:Int)-((d:Int)+(j:Int)+2)/2
def D_of (d j:Nat) : Int := (d:Int)-(j:Int)-1
def Wformula (d j:Nat) : Int := 1+(if 1≤Lmax_of d j then (2:Int)^(Lmax_of d j).toNat-1 else 0)+
  (if 0≤D_of d j then cntQ (D_of d j).toNat else 0)

theorem all_strings_fold_length (xs ys:List Nat) (h:xs.length=ys.length) :
    xs.foldr (fun _ acc => acc.flatMap (fun s:List Int => [0::s,1::s])) [[]]=
    ys.foldr (fun _ acc => acc.flatMap (fun s:List Int => [0::s,1::s])) [[]] := by
  induction xs generalizing ys with
  | nil =>
    have he:ys=[]:=List.length_eq_zero_iff.mp h.symm
    subst ys
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_cons,List.length_nil] at h; omega
    | cons y ys =>
      simp only [List.foldr_cons]
      rw [ih ys (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using h)]

theorem all_strings_succ (n:Nat) : all_strings (n+1)=(all_strings n).flatMap (fun s => [0::s,1::s]) := by
  unfold all_strings
  have he:(List.range (n+1)).length=(0::List.range n).length:=by simp only [List.length_range,List.length_cons]
  rw [all_strings_fold_length _ _ he]
  rfl

theorem in_flat_cons {x:Int} {xs:List Int} {l:List (List Int)}
    (h:x::xs∈l.flatMap (fun s => [0::s,1::s])) : xs∈l := by
  obtain ⟨s,hs,hm⟩:=List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq] at hm
  rcases hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact hs

theorem in_all_strings (n:Nat) (s:List Int) : s∈all_strings n ↔ s.length=n ∧ binary s := by
  induction n generalizing s with
  | zero =>
    change s∈[[]] ↔ _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro h
      subst s
      exact ⟨rfl,Forall.nil⟩
    · rintro ⟨hl,hb⟩
      exact List.length_eq_zero_iff.mp hl
  | succ n ih =>
    rw [all_strings_succ,List.mem_flatMap]
    constructor
    · rintro ⟨t,ht,hm⟩
      obtain ⟨hl,hb⟩:=(ih t).mp ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨by simp only [List.length_cons,hl],Forall.cons (Or.inl rfl) hb⟩
      · exact ⟨by simp only [List.length_cons,hl],Forall.cons (Or.inr rfl) hb⟩
    · rintro ⟨hl,hb⟩
      cases s with
      | nil => simp only [List.length_nil] at hl; omega
      | cons x xs =>
        obtain ⟨hx,hxs⟩:=(binary_cons_iff x xs).mp hb
        refine ⟨xs,(ih xs).mpr ⟨by simp only [List.length_cons] at hl; omega,hxs⟩,?_⟩
        rcases hx with rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false,true_or,or_true]

theorem nodup_flat_binary (l:List (List Int)) (hl:l.Nodup) :
    (l.flatMap (fun s => [0::s,1::s])).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha,hl⟩:=List.nodup_cons.mp hl
    simp only [List.flatMap_cons,List.cons_append,List.nil_append]
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with he | hm
      · have hh:=List.cons.inj he
        omega
      · exact ha (in_flat_cons hm)
    · exact List.nodup_cons.mpr ⟨fun hm => ha (in_flat_cons hm),ih hl⟩

theorem nodup_all_strings (n:Nat) : (all_strings n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨by simp only [List.not_mem_nil,not_false_eq_true],List.nodup_nil⟩
  | succ n ih => rw [all_strings_succ]; exact nodup_flat_binary _ ih
end CF09P093
