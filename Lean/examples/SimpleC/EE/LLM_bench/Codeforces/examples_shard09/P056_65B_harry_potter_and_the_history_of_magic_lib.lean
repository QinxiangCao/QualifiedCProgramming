import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
import ListLib.General.Length
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def FourDigits (x : Int) (d : List Int) : Prop := Zlength d=4 ∧ Forall (fun z=>0≤z ∧ z≤9) d ∧ Znth 0 d 0≠0 ∧ x=1000*Znth 0 d 0+100*Znth 1 d 0+10*Znth 2 d 0+Znth 3 d 0
noncomputable def AtMostOneDigit (x y : Int) : Prop := ∃ a b,FourDigits x a ∧ FourDigits y b ∧ SumLib.sum (fun i:Int=>(0≤i ∧ i<Zlength a) ∧ Znth i a 0≠Znth i b 0) (fun _=>1)≤1
noncomputable def ValidYears (src out : List Int) : Prop := Zlength out=Zlength src ∧ mono_nondec out ∧ Forall (fun y=>1000≤y ∧ y≤2011) out ∧ ∀ i,0≤i ∧ i<Zlength src → AtMostOneDigit (Znth i src 0) (Znth i out 0)
def Pre (_years : List Int) : Prop := True
noncomputable def Spec (years : List Int) (out : Option (List Int)) : Prop := (out=none ∧ ¬∃ y,ValidYears years y) ∨ ∃ y,out=some y ∧ ValidYears years y
def YearDigits (y : Int) : List Int := [Z.div y 1000,Z.modulo (Z.div y 100) 10,Z.modulo (Z.div y 10) 10,Z.modulo y 10]
def DigitsValue (d : List Int) : Int := 1000*Znth 0 d 0+100*Znth 1 d 0+10*Znth 2 d 0+Znth 3 d 0
def DigitLower (pos : Int) : Int := if pos=0 then 1 else 0
def CandidateValue (y pos v : Int) : Int := DigitsValue (replace_Znth pos v (YearDigits y))
noncomputable def LegalNext (y prev cand : Int) : Prop := (1000≤cand ∧ cand≤2011) ∧ prev≤cand ∧ AtMostOneDigit y cand
def CursorCandidate (y pos next cand : Int) : Prop := ∃ p v,(0≤p ∧ p<4) ∧ (DigitLower p≤v ∧ v≤9) ∧ (p<pos ∨ (p=pos ∧ v<next)) ∧ cand=CandidateValue y p v
noncomputable def BestScanned (y prev pos next best : Int) : Prop := (best= -1 ∧ ∀ cand,CursorCandidate y pos next cand → ¬LegalNext y prev cand) ∨ (CursorCandidate y pos next best ∧ LegalNext y prev best ∧ ∀ cand,CursorCandidate y pos next cand → LegalNext y prev cand → best≤cand)
noncomputable def MinimalNext (y prev best : Int) : Prop := LegalNext y prev best ∧ ∀ cand,LegalNext y prev cand → best≤cand
noncomputable def NextYearResult (y prev result : Int) : Prop := (result= -1 ∧ ∀ cand,¬LegalNext y prev cand) ∨ MinimalNext y prev result
def PreviousYear (out : List Int) : Int := if Zlength out=0 then 1000 else Znth (Zlength out-1) out 1000
noncomputable def GreedyPrefix (years out : List Int) : Prop := Zlength out≤Zlength years ∧ ∀ i,0≤i ∧ i<Zlength out → MinimalNext (Znth i years 0) (if i=0 then 1000 else Znth (i-1) out 1000) (Znth i out 0)

theorem div_eq (x d : Int) (h:0≤d) : Z.div x d=x/d := Int.fdiv_eq_ediv_of_nonneg x h
theorem mod_eq (x d : Int) (h:0≤d) : Z.modulo x d=x%d := Int.fmod_eq_emod_of_nonneg x h
theorem digits_shape (d : List Int) (h:Zlength d=4) : ∃ a b c e,d=[a,b,c,e] := by
  cases d with
  | nil => change (0:Int)=4 at h;omega
  | cons a xs =>
    cases xs with
    | nil => change (1:Int)=4 at h;omega
    | cons b xs =>
      cases xs with
      | nil => change (2:Int)=4 at h;omega
      | cons c xs =>
        cases xs with
        | nil => change (3:Int)=4 at h;omega
        | cons e xs =>
          have hlen:xs.length=0 := by change ((xs.length+4:Nat):Int)=4 at h;omega
          cases xs with
          | nil => exact ⟨a,b,c,e,rfl⟩
          | cons x xs => simp only[List.length_cons] at hlen;omega

theorem digits_four (y : Int) (hy:1000≤y ∧ y≤9999) : FourDigits y (YearDigits y) := by
  have h10:Z.div y 10=y/10 := div_eq _ _ (by omega)
  have h100:Z.div y 100=y/100 := div_eq _ _ (by omega)
  have h1000:Z.div y 1000=y/1000 := div_eq _ _ (by omega)
  have hm:∀ x:Int,Z.modulo x 10=x%10 := fun x=>mod_eq x 10 (by omega)
  unfold FourDigits YearDigits
  rw[h10,h100,h1000,hm,hm,hm]
  refine ⟨rfl,?_,?_,?_⟩
  · exact .cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil)))
  · change y/1000≠0;omega
  · change y=1000*(y/1000)+100*(y/100%10)+10*(y/10%10)+y%10
    omega

theorem four_canonical (x : Int) (d : List Int) (h:FourDigits x d) : d=YearDigits x := by
  obtain ⟨a,b,c,e,rfl⟩:=digits_shape d h.1
  have ha:=h.2.1.mem (show a∈[a,b,c,e] by simp only[List.mem_cons,List.not_mem_nil,or_false,eq_self,true_or,or_true])
  have hb:=h.2.1.mem (show b∈[a,b,c,e] by simp only[List.mem_cons,List.not_mem_nil,or_false,eq_self,true_or,or_true])
  have hc:=h.2.1.mem (show c∈[a,b,c,e] by simp only[List.mem_cons,List.not_mem_nil,or_false,eq_self,true_or,or_true])
  have he:=h.2.1.mem (show e∈[a,b,c,e] by simp only[List.mem_cons,List.not_mem_nil,or_false,eq_self,true_or,or_true])
  have hv:x=1000*a+100*b+10*c+e := h.2.2.2
  unfold YearDigits
  rw[div_eq x 1000 (by omega),div_eq x 100 (by omega),div_eq x 10 (by omega),mod_eq _ 10 (by omega),mod_eq _ 10 (by omega),mod_eq _ 10 (by omega)]
  have h0:a=x/1000 := by omega
  have h1:b=x/100%10 := by omega
  have h2:c=x/10%10 := by omega
  have h3:e=x%10 := by omega
  rw[←h0,←h1,←h2,←h3]

theorem cursor_step (y pos v cand : Int) (hp:0≤pos ∧ pos<4) (hv:DigitLower pos≤v ∧ v≤9) : CursorCandidate y pos (v+1) cand ↔ CursorCandidate y pos v cand ∨ cand=CandidateValue y pos v := by
  constructor
  · rintro ⟨p,w,hp',hw,hbefore,he⟩
    rcases hbefore with hlt|⟨rfl,hlt⟩
    · exact Or.inl ⟨p,w,hp',hw,Or.inl hlt,he⟩
    · by_cases h:w<v
      · exact Or.inl ⟨p,w,hp',hw,Or.inr ⟨rfl,h⟩,he⟩
      · have hwv:w=v := by omega
        exact Or.inr (hwv ▸ he)
  · rintro (⟨p,w,hp',hw,hbefore,he⟩|he)
    · refine ⟨p,w,hp',hw,?_,he⟩
      rcases hbefore with hlt|⟨rfl,hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl,by omega⟩
    · exact ⟨pos,v,hp,hv,Or.inr ⟨rfl,by omega⟩,he⟩

theorem scan_accept (y prev pos v old cand : Int) (hp:0≤pos ∧ pos<4) (hv:DigitLower pos≤v ∧ v≤9)
    (hold:BestScanned y prev pos v old) (he:cand=CandidateValue y pos v) (hl:LegalNext y prev cand) (hb:old= -1 ∨ cand<old) : BestScanned y prev pos (v+1) cand := by
  right
  refine ⟨(cursor_step y pos v cand hp hv).mpr (Or.inr he),hl,?_⟩
  intro other ho hol
  rcases (cursor_step y pos v other hp hv).mp ho with ho|ho
  · rcases hold with ⟨hold,hn⟩|⟨_,hold,hmin⟩
    · exact False.elim (hn other ho hol)
    · have hm:=hmin other ho hol
      have hlo:=hold.1
      rcases hb with hb|hb <;> omega
  · rw[←he] at ho;omega

theorem scan_reject (y prev pos v old cand : Int) (hp:0≤pos ∧ pos<4) (hv:DigitLower pos≤v ∧ v≤9)
    (hold:BestScanned y prev pos v old) (he:cand=CandidateValue y pos v) (hr:¬LegalNext y prev cand ∨ (old≠ -1 ∧ old≤cand)) : BestScanned y prev pos (v+1) old := by
  rcases hold with ⟨hold,hn⟩|⟨hc,hl,hmin⟩
  · left;refine ⟨hold,?_⟩
    intro other ho hol
    rcases (cursor_step y pos v other hp hv).mp ho with ho|ho
    · exact hn other ho hol
    · rw[←he] at ho;subst other
      rcases hr with hr|hr
      · exact hr hol
      · exact hr.1 hold
  · right;refine ⟨(cursor_step y pos v old hp hv).mpr (Or.inl hc),hl,?_⟩
    intro other ho hol
    rcases (cursor_step y pos v other hp hv).mp ho with ho|ho
    · exact hmin other ho hol
    · rw[←he] at ho;subst other
      rcases hr with hr|hr
      · exact False.elim (hr hol)
      · exact hr.2

theorem lower_bounds (pos : Int) : 0≤DigitLower pos ∧ DigitLower pos≤1 := by
  unfold DigitLower;split <;> omega
theorem cursor_finished (y pos cand : Int) (hp:0≤pos ∧ pos<4) : CursorCandidate y pos 10 cand ↔ CursorCandidate y (pos+1) (DigitLower (pos+1)) cand := by
  constructor <;> rintro ⟨p,v,hp',hv,hbefore,he⟩ <;> refine ⟨p,v,hp',hv,?_,he⟩
  · left;rcases hbefore with h|⟨h,hv⟩ <;> omega
  · rcases hbefore with h|⟨h,hv'⟩
    · by_cases he:p<pos
      · exact Or.inl he
      · exact Or.inr ⟨by omega,by omega⟩
    · subst p;omega
theorem scan_finished (y prev pos best : Int) (hp:0≤pos ∧ pos<4) (h:BestScanned y prev pos 10 best) : BestScanned y prev (pos+1) (DigitLower (pos+1)) best := by
  rcases h with ⟨he,hn⟩|⟨hc,hl,hm⟩
  · exact Or.inl ⟨he,fun c hc=>hn c ((cursor_finished y pos c hp).mpr hc)⟩
  · exact Or.inr ⟨(cursor_finished y pos best hp).mp hc,hl,fun c hc=>hm c ((cursor_finished y pos c hp).mpr hc)⟩
theorem scan_init (y prev : Int) : BestScanned y prev 0 (DigitLower 0) (-1) := by
  left;refine ⟨rfl,?_⟩
  rintro cand ⟨p,v,hp,hv,hbefore,he⟩ _
  rcases hbefore with h|⟨rfl,h⟩ <;> omega
theorem fold_ones {A : Type} (xs : List A) : xs.foldr (fun _ (acc : Int)=>1+acc) 0=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only[List.foldr_cons,List.length_cons,ih];omega
theorem card_one {A : Type} (P : A → Prop) [SumLib.Finite P] (x : A) (h:∀ y,P y → y=x) : SumLib.sum P (fun _=>1)≤1 := by
  classical
  have hb:=List.Subperm.length_le (List.subperm_of_subset (show (SumLib.enum (P:=P)).Nodup from SumLib.enum_nodup) (l₂:=[x]) (fun y hy=>List.mem_singleton.mpr (h y ((SumLib.enum_ok y).mpr hy))))
  unfold SumLib.sum
  rw[fold_ones]
  simp only[List.length_singleton] at hb
  exact_mod_cast hb
theorem card_two {A : Type} (P : A → Prop) [SumLib.Finite P] (x y : A) (hx:P x) (hy:P y) (he:x≠y) : 2≤SumLib.sum P (fun _=>1) := by
  classical
  have hnd:([x,y]:List A).Nodup := by simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_false_eq_true,and_true];exact he
  have hb:=List.Subperm.length_le (List.subperm_of_subset hnd (l₂:=SumLib.enum (P:=P)) (by
    intro z hz
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (SumLib.enum_ok _).mp hx
    · exact (SumLib.enum_ok _).mp hy))
  unfold SumLib.sum
  rw[fold_ones]
  change 2≤(SumLib.enum (P:=P)).length at hb
  exact_mod_cast hb
theorem replace_bounds (d : List Int) (pos v : Int) (hd:Forall (fun z=>0≤z ∧ z≤9) d) (hp:0≤pos ∧ pos<Zlength d) (hv:0≤v ∧ v≤9) : Forall (fun z=>0≤z ∧ z≤9) (replace_Znth pos v d) := by
  apply (Forall_Znth _ 0 _).mpr
  intro i hi
  rw[Zlength_replace_Znth] at hi
  by_cases he:pos=i
  · subst i;rw[Znth_replace_Znth_Same 0 d pos v hp];exact hv
  · rw[Znth_replace_Znth_Diff 0 d pos i v hp hi he]
    exact (Forall_Znth _ 0 d).mp hd i hi
theorem candidate_four (y pos v : Int) (hy:1000≤y ∧ y≤9999) (hp:0≤pos ∧ pos<4) (hv:DigitLower pos≤v ∧ v≤9) : FourDigits (CandidateValue y pos v) (replace_Znth pos v (YearDigits y)) := by
  have hd:=digits_four y hy
  have hb:=lower_bounds pos
  have hp':0≤pos ∧ pos<Zlength (YearDigits y) := hp
  refine ⟨(Zlength_replace_Znth _ _ _).trans hd.1,replace_bounds _ _ _ hd.2.1 hp' ⟨by omega,hv.2⟩,?_,rfl⟩
  by_cases he:pos=0
  · subst pos;rw[Znth_replace_Znth_Same 0 _ 0 v hp']
    have he:DigitLower 0=1 := rfl
    rw[he] at hv;omega
  · rw[Znth_replace_Znth_Diff 0 _ pos 0 v hp' (by rw[hd.1];omega) he]
    exact hd.2.2.1
theorem candidate_one (y pos v : Int) (hy:1000≤y ∧ y≤9999) (hp:0≤pos ∧ pos<4) (hv:DigitLower pos≤v ∧ v≤9) : AtMostOneDigit y (CandidateValue y pos v) := by
  refine ⟨YearDigits y,replace_Znth pos v (YearDigits y),digits_four y hy,candidate_four y pos v hy hp hv,?_⟩
  apply card_one _ pos
  rintro i ⟨hi,hd⟩
  by_contra hn
  have hp':0≤pos ∧ pos<Zlength (YearDigits y) := hp
  exact hd (Znth_replace_Znth_Diff 0 _ pos i v hp' hi (Ne.symm hn)).symm

theorem legal_enumerated (y prev cand : Int) (h:LegalNext y prev cand) : CursorCandidate y 4 (DigitLower 4) cand := by
  obtain ⟨a,b,ha,hb,hcard⟩:=h.2.2
  have haeq:=four_canonical y a ha
  have hbeq:=four_canonical cand b hb
  have choose : ∃ p,(0≤p ∧ p<4) ∧ (∀ j,0≤j ∧ j<4 → j≠p → Znth j a 0=Znth j b 0) := by
    by_cases hd:∃ p,(0≤p ∧ p<4) ∧ Znth p a 0≠Znth p b 0
    · obtain ⟨p,hp,hd⟩:=hd
      refine ⟨p,hp,?_⟩
      intro j hj hne
      by_contra hdiff
      have hc:=card_two (fun i:Int=>(0≤i ∧ i<Zlength a) ∧ Znth i a 0≠Znth i b 0) p j ⟨by rw[ha.1];exact hp,hd⟩ ⟨by rw[ha.1];exact hj,hdiff⟩ (Ne.symm hne)
      omega
    · exact ⟨0,by omega,fun j hj _=>by by_contra hn;exact hd ⟨j,hj,hn⟩⟩
  obtain ⟨p,hp,hagree⟩:=choose
  have hv:DigitLower p≤Znth p b 0 ∧ Znth p b 0≤9 := by
    have hv:0≤Znth p b 0 ∧ Znth p b 0≤9 := (Forall_Znth _ 0 b).mp hb.2.1 p (by rw[hb.1];exact hp)
    unfold DigitLower;split
    · rename_i he;subst p;have hn:=hb.2.2.1;omega
    · exact hv
  have hrepl:b=replace_Znth p (Znth p b 0) a := by
    apply (ListLib.list_eq_ext _ _ 0).mpr
    refine ⟨?_,?_⟩
    · change Zlength b=Zlength (replace_Znth p (Znth p b 0) a)
      rw[Zlength_replace_Znth,ha.1,hb.1]
    · intro j hj
      change Znth j b 0=Znth j (replace_Znth p (Znth p b 0) a) 0
      have hj':0≤j ∧ j<Zlength a := by change 0≤j ∧ j<Zlength b at hj;rw[ha.1];rw[hb.1] at hj;exact hj
      by_cases he:p=j
      · subst j;exact (Znth_replace_Znth_Same 0 a p (Znth p b 0) hj').symm
      · rw[Znth_replace_Znth_Diff 0 a p j (Znth p b 0) (by rw[ha.1];exact hp) hj' he]
        exact (hagree j (by rw[ha.1] at hj';exact hj') (Ne.symm he)).symm
  refine ⟨p,Znth p b 0,hp,hv,Or.inl hp.2,?_⟩
  change cand=DigitsValue (replace_Znth p (Znth p b 0) (YearDigits y))
  rw[←haeq,←hrepl]
  exact hb.2.2.2
theorem scan_complete (y prev best : Int) (h:BestScanned y prev 4 (DigitLower 4) best) : NextYearResult y prev best := by
  rcases h with ⟨he,hn⟩|⟨hc,hl,hm⟩
  · exact Or.inl ⟨he,fun c hl=>hn c (legal_enumerated y prev c hl) hl⟩
  · exact Or.inr ⟨hl,fun c hl=>hm c (legal_enumerated y prev c hl) hl⟩

theorem overwrite (i x y : Int) (xs : List Int) : replace_Znth i x (replace_Znth i y xs)=replace_Znth i x xs := by
  unfold replace_Znth
  generalize i.toNat=n
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons a xs ih => cases n with
    | zero => rfl
    | succ n => change a::replace_nth n (replace_nth n xs y) x=a::replace_nth n xs x;rw[ih]
theorem restore (i x : Int) (xs : List Int) : replace_Znth i (Znth i xs 0) (replace_Znth i x xs)=xs := by
  rw[overwrite,replace_Znth_Znth]
theorem previous_bounds (years done : List Int) (h:GreedyPrefix years done) : 1000≤PreviousYear done ∧ PreviousYear done≤2011 := by
  unfold PreviousYear
  split
  · omega
  · rename_i hn
    have hz:=Zlength_nonneg done
    have hi:0≤Zlength done-1 ∧ Zlength done-1<Zlength done := by omega
    rw[Znth_indep done (Zlength done-1) 1000 0 hi]
    exact (h.2 _ hi).1.1
theorem previous_snoc (done : List Int) (x : Int) : PreviousYear (done++[x])=x := by
  unfold PreviousYear
  have hl:Zlength (done++[x])=Zlength done+1 := by rw[Zlength_app];rfl
  have hz:=Zlength_nonneg done
  rw[hl,if_neg (by omega)]
  rw[app_Znth2 1000 done [x] (Zlength done+1-1) (by omega)]
  have he:Zlength done+1-1-Zlength done=0 := by omega
  rw[he];rfl
theorem greedy_empty (years : List Int) : GreedyPrefix years [] := by
  refine ⟨Zlength_nonneg years,?_⟩
  intro i hi;change 0≤i ∧ i<0 at hi;omega
theorem app_Znth1 (d : Int) (xs ys : List Int) (i : Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (xs++ys) d=Znth i xs d := ListLib.app_Znth1 d xs ys i hi

theorem greedy_snoc (years done : List Int) (x : Int) (hlen:Zlength done<Zlength years) (h:GreedyPrefix years done) (hn:MinimalNext (Znth (Zlength done) years 0) (PreviousYear done) x) : GreedyPrefix years (done++[x]) := by
  have hl:Zlength (done++[x])=Zlength done+1 := by rw[Zlength_app];rfl
  have hz:=Zlength_nonneg done
  refine ⟨by rw[hl];omega,?_⟩
  intro j hj
  rw[hl] at hj
  by_cases hold:j<Zlength done
  · rw[app_Znth1 0 done [x] j ⟨hj.1,hold⟩]
    by_cases h0:j=0
    · rw[if_pos h0];have hh:=h.2 j ⟨hj.1,hold⟩;rw[if_pos h0] at hh;exact hh
    · rw[if_neg h0,app_Znth1 1000 done [x] (j-1) (by omega)]
      have hh:=h.2 j ⟨hj.1,hold⟩;rw[if_neg h0] at hh;exact hh
  · have he:j=Zlength done := by omega
    subst j
    rw[app_Znth2 0 done [x] (Zlength done) (le_refl _),Int.sub_self]
    change MinimalNext (Znth (Zlength done) years 0) (if Zlength done=0 then 1000 else Znth (Zlength done-1) (done++[x]) 1000) x
    unfold PreviousYear at hn
    by_cases h0:Zlength done=0
    · rw[if_pos h0] at hn ⊢;exact hn
    · rw[if_neg h0] at hn ⊢
      rw[app_Znth1 1000 done [x] (Zlength done-1) (by omega)]
      exact hn
theorem greedy_valid (years done : List Int) (h:GreedyPrefix years done) (hl:Zlength done=Zlength years) : ValidYears years done := by
  refine ⟨hl,?_,?_,?_⟩
  · apply adj_pairs_weak (·≤·) done (fun _=>le_refl _) (fun _ _ _=>le_trans)
    intro j hj hj1
    have hp: j+1≠0 := by omega
    have hv:=(h.2 (j+1) (by omega)).1.2.1
    rw[if_neg hp] at hv
    have he:j+1-1=j := by omega
    rw[he,Znth_indep done j 1000 0 (by omega)] at hv
    exact hv
  · exact (Forall_Znth _ 0 done).mpr (fun i hi=>(h.2 i hi).1.1)
  · intro i hi;exact (h.2 i (by omega)).1.2.2
theorem greedy_dominates (years done out : List Int) (h:GreedyPrefix years done) (hv:ValidYears years out) (k : Int) (hk:0≤k ∧ k<Zlength done) : Znth k done 0≤Znth k out 0 := by
  have key:∀ n:Nat,(n:Int)<Zlength done → Znth (n:Int) done 0≤Znth (n:Int) out 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      apply (h.2 0 ⟨by omega,hn⟩).2
      have hi:0≤(0:Int) ∧ 0<Zlength out := by have hl:=h.1;have hl':=hv.1;omega
      have hb:=(Forall_Znth _ 0 out).mp hv.2.2.1 0 hi
      refine ⟨hb,?_,hv.2.2.2 0 (by have hl:=hv.1;omega)⟩
      simpa only[↓reduceIte] using hb.1
    | succ n ih =>
      intro hn
      have hn0:0≤(n:Int) := Int.natCast_nonneg n
      have ih':=ih (by omega)
      have hi:0≤(n.succ:Int) ∧ (n.succ:Int)<Zlength out := by have hl:=h.1;have hl':=hv.1;omega
      have hm:=hv.2.1 (n:Int) (n.succ:Int) hn0 (by omega) hi.2
      apply (h.2 n.succ ⟨by omega,hn⟩).2
      refine ⟨(Forall_Znth _ 0 out).mp hv.2.2.1 n.succ hi,?_,hv.2.2.2 n.succ (by have hl:=hv.1;omega)⟩
      rw[if_neg (by omega)]
      have he:(n.succ:Int)-1=n := by omega
      rw[he,Znth_indep done n 1000 0 ⟨hn0,by omega⟩]
      exact le_trans ih' hm
  have he:(k.toNat:Int)=k := Int.toNat_of_nonneg hk.1
  simpa only[he] using key k.toNat (by omega)
theorem greedy_impossible (years done : List Int) (h:GreedyPrefix years done) (hi:Zlength done<Zlength years) (hn:∀ cand,¬LegalNext (Znth (Zlength done) years 0) (PreviousYear done) cand) : ¬∃ out,ValidYears years out := by
  rintro ⟨out,hv⟩
  have hz:=Zlength_nonneg done
  have hidx:0≤Zlength done ∧ Zlength done<Zlength out := by have hl:=hv.1;omega
  apply hn (Znth (Zlength done) out 0)
  refine ⟨(Forall_Znth _ 0 out).mp hv.2.2.1 _ hidx,?_,hv.2.2.2 _ ⟨hz,hi⟩⟩
  unfold PreviousYear
  split
  · exact ((Forall_Znth _ 0 out).mp hv.2.2.1 _ hidx).1
  · rename_i he
    have hb:0≤Zlength done-1 ∧ Zlength done-1<Zlength done := by omega
    rw[Znth_indep done (Zlength done-1) 1000 0 hb]
    exact le_trans (greedy_dominates years done out h hv _ hb) (hv.2.1 _ _ hb.1 (by omega) hidx.2)

theorem quotient_digits (y : Int) (hy:0≤y) : [Z.quot y 1000,Z.rem (Z.quot y 100) 10,Z.rem (Z.quot y 10) 10,Z.rem y 10]=YearDigits y := by
  unfold YearDigits
  have q:∀ d:Int,0≤d → Z.quot y d=Z.div y d := fun d hd=>by rw[div_eq y d hd];exact Int.tdiv_eq_ediv_of_nonneg hy
  rw[q 1000 (by omega),q 100 (by omega),q 10 (by omega)]
  have r:∀ x:Int,0≤x → Z.rem x 10=Z.modulo x 10 := fun x hx=>by rw[mod_eq x 10 (by omega)];exact Int.tmod_eq_emod_of_nonneg hx
  rw[r y hy,r (Z.div y 100) (by rw[div_eq y 100 (by omega)];omega),r (Z.div y 10) (by rw[div_eq y 10 (by omega)];omega)]
theorem replace_snoc (done : List Int) (old value : Int) : replace_Znth (Zlength done) value (done++[old])=done++[value] := by
  induction done with
  | nil => rfl
  | cons a xs ih =>
    change a::replace_nth xs.length (xs++[old]) value=a::(xs++[value])
    exact congrArg (List.cons a) ih

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib
