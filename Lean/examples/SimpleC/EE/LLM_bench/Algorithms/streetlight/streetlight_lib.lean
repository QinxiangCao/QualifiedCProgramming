import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Relations
import Mathlib.Data.List.Perm.Subperm
import AUXLib.MonotonicList
import Mathlib.Algebra.Order.BigOperators.Group.List
import MaxMinLib.MaxMin
import SumLib.ZRange
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Algorithms.streetlight.streetlight_lib
open AUXLib MaxMinLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

inductive StreetlightPlanFacts (positions powers : List Int) (start : Int) :
    Int → Int → Int → Int → Prop where
  | initial : (0 ≤ start ∧ start < Zlength positions) → Zlength powers=Zlength positions →
      StreetlightPlanFacts positions powers start start start start 0
  | left (left right endpoint cost : Int) : 0 ≤ left → (left < start ∧ start ≤ right) →
      right < Zlength positions → StreetlightPlanFacts positions powers start (left+1) right endpoint cost →
      StreetlightPlanFacts positions powers start left right left
        (cost+(Znth endpoint positions 0-Znth left positions 0)*(powers.sum-(sublist (left+1) (right+1) powers).sum))
  | right (left right endpoint cost : Int) : 0 ≤ left → (left ≤ start ∧ start < right) →
      right < Zlength positions → StreetlightPlanFacts positions powers start left (right-1) endpoint cost →
      StreetlightPlanFacts positions powers start left right right
        (cost+(Znth right positions 0-Znth endpoint positions 0)*(powers.sum-(sublist left right powers).sum))

noncomputable def StreetlightCompletePlanFacts
    (positions powers : List Int) (start cost : Int) : Prop :=
  ∃ endpoint,
    StreetlightPlanFacts positions powers start
      0 (Zlength positions - 1) endpoint cost

noncomputable def StreetlightMinimumEnergyFacts
    (positions powers : List Int) (start answer : Int) : Prop :=
  min_value_of_subset (· ≤ ·)
    (fun cost => StreetlightCompletePlanFacts positions powers start cost)
    (fun cost => cost)
    answer

noncomputable def StreetlightTableShape
    (table : List (List Int)) (n : Int) : Prop :=
  Zlength table = n ∧
  ∀ row, (0 ≤ row ∧ row < n) → Zlength (Znth row table []) = n

noncomputable def StreetlightPrefixProgressFacts
    (powers pref : List Int) (done : Int) : Prop :=
  Zlength pref = done + 1 ∧
  ∀ k, (0 ≤ k ∧ k ≤ done) →
    Znth k pref 0 = List.sum (sublist 0 k powers)

noncomputable def StreetlightInfRowsFacts
    (table : List (List Int)) (n rows_done : Int) : Prop :=
  StreetlightTableShape table n ∧
  ∀ row col,
    (0 ≤ row ∧ row < rows_done) →
    (0 ≤ col ∧ col < n) →
    Znth col (Znth row table []) 0 = 2147483647

noncomputable def StreetlightInfProgressFacts
    (table : List (List Int)) (n row next_col : Int) : Prop :=
  StreetlightInfRowsFacts table n row ∧
  ∀ col,
    (0 ≤ col ∧ col < next_col) →
    Znth col (Znth row table []) 0 = 2147483647

noncomputable def StreetlightEndpointMinimumFacts
    (positions powers : List Int) (start left right endpoint answer : Int) : Prop :=
  min_value_of_subset (· ≤ ·)
    (fun cost =>
       StreetlightPlanFacts positions powers start left right endpoint cost)
    (fun cost => cost)
    answer

noncomputable def StreetlightLeftEntryCorrectFacts
    (positions powers : List Int) (start left right value : Int) : Prop :=
  (left = start ∧ right = start ∧ value = 0) ∨
  (left < start ∧
   StreetlightEndpointMinimumFacts
     positions powers start left right left value) ∨
  (left = start ∧ start < right ∧ value = 2147483647)

noncomputable def StreetlightRightEntryCorrectFacts
    (positions powers : List Int) (start left right value : Int) : Prop :=
  (left = start ∧ right = start ∧ value = 0) ∨
  (start < right ∧
   StreetlightEndpointMinimumFacts
     positions powers start left right right value) ∨
  (left < start ∧ right = start ∧ value = 2147483647)

noncomputable def StreetlightIntervalCorrectFacts
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (start left right : Int) : Prop :=
  StreetlightLeftEntryCorrectFacts positions powers start left right
    (Znth right (Znth left left_table []) 0) ∧
  StreetlightRightEntryCorrectFacts positions powers start left right
    (Znth right (Znth left right_table []) 0)

noncomputable def StreetlightLengthsDoneFacts
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (n start next_len : Int) : Prop :=
  StreetlightTableShape left_table n ∧
  StreetlightTableShape right_table n ∧
  ∀ len left right,
    (1 ≤ len ∧ len < next_len) →
    right = left + len - 1 →
    0 ≤ left →
    right < n →
    (left ≤ start ∧ start ≤ right) →
    StreetlightIntervalCorrectFacts
      positions powers left_table right_table start left right

noncomputable def StreetlightLeftProgressFacts
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (n start len next_left : Int) : Prop :=
  StreetlightLengthsDoneFacts
    positions powers left_table right_table n start len ∧
  ∀ left right,
    (0 ≤ left ∧ left < next_left) →
    right = left + len - 1 →
    right < n →
    (left ≤ start ∧ start ≤ right) →
    StreetlightIntervalCorrectFacts
      positions powers left_table right_table start left right

noncomputable def StreetlightLeftEndpointReadyFacts
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (n start len left : Int) : Prop :=
  StreetlightLeftProgressFacts
    positions powers left_table right_table n start len left ∧
  let right := left + len - 1;
  StreetlightLeftEntryCorrectFacts positions powers start left right
    (Znth right (Znth left left_table []) 0)

noncomputable def StreetlightFinalCandidatesFacts
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (start left_answer right_answer : Int) : Prop :=
  let right := Zlength positions - 1;
  StreetlightLeftEntryCorrectFacts positions powers start 0 right left_answer ∧
  StreetlightRightEntryCorrectFacts positions powers start 0 right right_answer ∧
  StreetlightMinimumEnergyFacts
    positions powers start (min left_answer right_answer)

noncomputable def StreetlightState : Type := ((Int × Int) × Int) × Int

noncomputable def StreetlightStep (positions powers : List Int) (start : Int)
    (before after : StreetlightState) : Prop :=
  ∃ left right endpoint cost,
    (0 ≤ left ∧ (left < start ∧ start ≤ right) ∧ right < Zlength positions ∧
     before = (((left+1,right),endpoint),cost) ∧
     after = (((left,right),left), cost +
       (Znth endpoint positions 0 - Znth left positions 0) *
       (List.sum powers - List.sum (sublist (left + 1) (right + 1) powers)))) ∨
    (0 ≤ left ∧ (left ≤ start ∧ start < right) ∧ right < Zlength positions ∧
     before = (((left,right-1),endpoint),cost) ∧
     after = (((left,right),right), cost +
       (Znth right positions 0 - Znth endpoint positions 0) *
       (List.sum powers - List.sum (sublist left right powers))))

noncomputable def StreetlightPlan (positions powers : List Int) (start left right endpoint cost : Int) : Prop :=
  (0 ≤ start ∧ start < Zlength positions) ∧
  clos_refl_trans
    (StreetlightStep positions powers start)
    (((start,start),start),0) (((left,right),endpoint),cost)

noncomputable def StreetlightCompletePlan (positions powers : List Int) (start cost : Int) : Prop :=
  ∃ endpoint, StreetlightPlan positions powers start 0 (Zlength positions - 1) endpoint cost

noncomputable def StreetlightMinimumEnergy (positions powers : List Int) (start answer : Int) : Prop :=
  min_value_of_subset (· ≤ ·) (StreetlightCompletePlan positions powers start) (fun cost : Int => cost) answer

noncomputable def StreetlightRowLength (row : List Int) : Int := Zlength row

noncomputable def StreetlightPrefixProgress (powers pref : List Int) (done : Int) : Prop :=
  ∀ k, (0 ≤ k ∧ k ≤ done) → Znth k pref 0 = List.sum (sublist 0 k powers)

noncomputable def StreetlightInfRows (table : List (List Int)) (_n rows_done : Int) : Prop :=
  AUXLib.Forall (AUXLib.Forall (Eq 2147483647)) (sublist 0 rows_done table)

noncomputable def StreetlightInfProgress (table : List (List Int)) (n row next_col : Int) : Prop :=
  StreetlightInfRows table n row ∧
  AUXLib.Forall (Eq 2147483647) (sublist 0 next_col (Znth row table []))

noncomputable def StreetlightEndpointMinimum
    (positions powers : List Int) (start left right endpoint answer : Int) : Prop :=
  min_value_of_subset (· ≤ ·)
    (fun cost =>
       StreetlightPlan positions powers start left right endpoint cost)
    (fun cost => cost)
    answer

noncomputable def StreetlightLeftEntryCorrect
    (positions powers : List Int) (start left right value : Int) : Prop :=
  (left = start ∧ right = start ∧ value = 0) ∨
  (left < start ∧
   StreetlightEndpointMinimum
     positions powers start left right left value) ∨
  (left = start ∧ start < right ∧ value = 2147483647)

noncomputable def StreetlightRightEntryCorrect
    (positions powers : List Int) (start left right value : Int) : Prop :=
  (left = start ∧ right = start ∧ value = 0) ∨
  (start < right ∧
   StreetlightEndpointMinimum
     positions powers start left right right value) ∨
  (left < start ∧ right = start ∧ value = 2147483647)

noncomputable def StreetlightIntervalCorrect
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (start left right : Int) : Prop :=
  StreetlightLeftEntryCorrect positions powers start left right
    (Znth right (Znth left left_table []) 0) ∧
  StreetlightRightEntryCorrect positions powers start left right
    (Znth right (Znth left right_table []) 0)

noncomputable def StreetlightLengthsDone (positions powers : List Int)
    (left_table right_table : List (List Int)) (n start next_len : Int) : Prop :=
  ∀ len left right, (1 ≤ len ∧ len < next_len) → right = left + len - 1 →
    0 ≤ left → right < n → (left ≤ start ∧ start ≤ right) →
    StreetlightIntervalCorrect positions powers left_table right_table start left right

noncomputable def StreetlightLeftProgress
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (n start len next_left : Int) : Prop :=
  StreetlightLengthsDone
    positions powers left_table right_table n start len ∧
  ∀ left right,
    (0 ≤ left ∧ left < next_left) →
    right = left + len - 1 →
    right < n →
    (left ≤ start ∧ start ≤ right) →
    StreetlightIntervalCorrect
      positions powers left_table right_table start left right

noncomputable def StreetlightLeftEndpointReady
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (n start len left : Int) : Prop :=
  StreetlightLeftProgress
    positions powers left_table right_table n start len left ∧
  let right := left + len - 1;
  StreetlightLeftEntryCorrect positions powers start left right
    (Znth right (Znth left left_table []) 0)

noncomputable def StreetlightFinalCandidates
    (positions powers : List Int)
    (left_table right_table : List (List Int))
    (start left_answer right_answer : Int) : Prop :=
  let right := Zlength positions - 1;
  StreetlightLeftEntryCorrect positions powers start 0 right left_answer ∧
  StreetlightRightEntryCorrect positions powers start 0 right right_answer ∧
  StreetlightMinimumEnergy
    positions powers start (min left_answer right_answer)

noncomputable def StreetlightTravelAllowed (positions : List Int) (start : Int) (moves : List (Int × Int)) : Prop :=
  ∀ leg ∈ (start :: moves.map Prod.fst).zip moves,
    |Znth leg.1 positions 0-Znth leg.2.1 positions 0| ≤ leg.2.2
noncomputable def StreetlightWalkStep (powers : List Int) (state : (Int × Int) × Int) (move : Int × Int) : (Int × Int) × Int :=
  ((move.1,state.1.2-Znth move.1 powers 0),state.2+move.2*state.1.2)
noncomputable def StreetlightTourEnergy (powers : List Int) (start : Int) (moves : List (Int × Int)) : Int :=
  (moves.foldl (StreetlightWalkStep powers) ((start,powers.sum-Znth start powers 0),0)).2
noncomputable def StreetlightTourMinimumEnergy (positions powers : List Int) (start answer : Int) : Prop :=
  min_value_of_subset (· ≤ ·)
    (fun moves : List (Int × Int) =>
      ((SumLib.Zrange 0 start)++(SumLib.Zrange (start+1) (Zlength positions))).Perm (moves.map Prod.fst) ∧
      StreetlightTravelAllowed positions start moves)
    (StreetlightTourEnergy powers start) answer
noncomputable def StreetlightUnvisitedPower (powers : List Int) (left right : Int) : Int :=
  powers.sum-(sublist left (right+1) powers).sum

theorem plan_interval (p w : List Int) (s l r e v : Int)
    (h:StreetlightPlanFacts p w s l r e v) :
    (0 ≤ l ∧ l ≤ s) ∧ (s ≤ r ∧ r < Zlength p) ∧ (e=l ∨ e=r) := by
  induction h with
  | initial hs hw => exact ⟨⟨hs.1,le_refl _⟩,⟨le_refl _,hs.2⟩,Or.inl rfl⟩
  | left l r e v hl hs hr hp ih => exact ⟨⟨hl,le_of_lt hs.1⟩,⟨hs.2,hr⟩,Or.inl rfl⟩
  | right l r e v hl hs hr hp ih => exact ⟨⟨hl,hs.1⟩,⟨le_of_lt hs.2,hr⟩,Or.inr rfl⟩

theorem plan_shape (p w : List Int) (s l r e v : Int)
    (h:StreetlightPlanFacts p w s l r e v) : Zlength w=Zlength p := by
  induction h with
  | initial hs hw => exact hw
  | left l r e v hl hs hr hp ih => exact ih
  | right l r e v hl hs hr hp ih => exact ih

theorem plan_initial_only (p w : List Int) (s e v : Int)
    (h:StreetlightPlanFacts p w s s s e v) : e=s ∧ v=0 := by
  cases h with
  | initial hs hw => exact ⟨rfl,rfl⟩
  | left l r e v hl hs hr hp => omega
  | right l r e v hl hs hr hp => omega

theorem plan_equiv (p w : List Int) (s l r e v : Int) (hw:Zlength w=Zlength p) :
    StreetlightPlanFacts p w s l r e v ↔ StreetlightPlan p w s l r e v := by
  constructor
  · intro h
    induction h with
    | initial hs hw => exact ⟨hs,0,rfl⟩
    | left l r e v hl hs hr hp ih =>
      exact ⟨ih.1,clos_refl_trans_snoc ih.2 ⟨l,r,e,v,Or.inl ⟨hl,hs,hr,rfl,rfl⟩⟩⟩
    | right l r e v hl hs hr hp ih =>
      exact ⟨ih.1,clos_refl_trans_snoc ih.2 ⟨l,r,e,v,Or.inr ⟨hl,hs,hr,rfl,rfl⟩⟩⟩
  · rintro ⟨hs,reach⟩
    let P : StreetlightState → Prop := fun st => StreetlightPlanFacts p w s st.1.1.1 st.1.1.2 st.1.2 st.2
    have step : ∀ a b,StreetlightStep p w s a b → P a → P b := by
      intro a b hab ha
      rcases hab with ⟨l,r,e,v,hl|hr⟩
      · rcases hl with ⟨hl,hs,hr,rfl,rfl⟩
        exact StreetlightPlanFacts.left l r e v hl hs hr ha
      · rcases hr with ⟨hl,hs,hr,rfl,rfl⟩
        exact StreetlightPlanFacts.right l r e v hl hs hr ha
    have preserve : ∀ a b,clos_refl_trans (StreetlightStep p w s) a b → P a → P b := by
      intro a b hab
      induction hab using clos_refl_trans_induction_n1 with
      | hrefl a => exact fun h=>h
      | hstep a b c hab hbc ih => exact fun h=>step b c hbc (ih h)
    exact preserve _ _ reach (StreetlightPlanFacts.initial hs hw)

theorem min_identity (P : Int → Prop) (v : Int) :
    min_value_of_subset (· ≤ ·) P (fun x=>x) v ↔ P v ∧ ∀ x,P x → v≤x := by
  constructor
  · rintro ⟨a,⟨ha,hm⟩,rfl⟩;exact ⟨ha,hm⟩
  · rintro ⟨ha,hm⟩;exact ⟨v,⟨ha,hm⟩,rfl⟩

theorem min_set_equiv (P Q : Int → Prop) (v : Int) (h:∀ x,P x ↔ Q x) :
    min_value_of_subset (· ≤ ·) P (fun x=>x) v ↔ min_value_of_subset (· ≤ ·) Q (fun x=>x) v := by
  rw[min_identity,min_identity]
  constructor
  · rintro ⟨ha,hm⟩;exact ⟨(h v).mp ha,fun x hx=>hm x ((h x).mpr hx)⟩
  · rintro ⟨ha,hm⟩;exact ⟨(h v).mpr ha,fun x hx=>hm x ((h x).mp hx)⟩

theorem endpoint_equiv (p w : List Int) (s l r e v : Int) (hw:Zlength w=Zlength p) :
    StreetlightEndpointMinimumFacts p w s l r e v ↔ StreetlightEndpointMinimum p w s l r e v :=
  min_set_equiv _ _ v (fun x=>plan_equiv p w s l r e x hw)

theorem minimum_equiv (p w : List Int) (s v : Int) (hw:Zlength w=Zlength p) :
    StreetlightMinimumEnergyFacts p w s v ↔ StreetlightMinimumEnergy p w s v := by
  apply min_set_equiv
  intro cost
  constructor
  · rintro ⟨e,he⟩;exact ⟨e,(plan_equiv p w s _ _ e cost hw).mp he⟩
  · rintro ⟨e,he⟩;exact ⟨e,(plan_equiv p w s _ _ e cost hw).mpr he⟩

theorem left_entry_equiv (p w : List Int) (s l r v : Int) (hw:Zlength w=Zlength p) :
    StreetlightLeftEntryCorrectFacts p w s l r v ↔ StreetlightLeftEntryCorrect p w s l r v := by
  unfold StreetlightLeftEntryCorrectFacts StreetlightLeftEntryCorrect
  rw[endpoint_equiv p w s l r l v hw]

theorem right_entry_equiv (p w : List Int) (s l r v : Int) (hw:Zlength w=Zlength p) :
    StreetlightRightEntryCorrectFacts p w s l r v ↔ StreetlightRightEntryCorrect p w s l r v := by
  unfold StreetlightRightEntryCorrectFacts StreetlightRightEntryCorrect
  rw[endpoint_equiv p w s l r r v hw]

theorem interval_equiv (p w : List Int) (lt rt : List (List Int)) (s l r : Int) (hw:Zlength w=Zlength p) :
    StreetlightIntervalCorrectFacts p w lt rt s l r ↔ StreetlightIntervalCorrect p w lt rt s l r := by
  unfold StreetlightIntervalCorrectFacts StreetlightIntervalCorrect
  rw[left_entry_equiv p w s l r _ hw,right_entry_equiv p w s l r _ hw]

theorem travel_cons (p : List Int) (current next duration : Int) (rest : List (Int × Int)) :
    StreetlightTravelAllowed p current ((next,duration)::rest) ↔
      |Znth current p 0-Znth next p 0|≤duration ∧ StreetlightTravelAllowed p next rest := by
  simp only[StreetlightTravelAllowed,List.map_cons,List.zip_cons_cons,List.mem_cons,forall_eq_or_imp]

theorem sum_bounds (xs : List Int) (low high : Int) (h:∀ x∈xs,low≤x ∧ x≤high) :
    (xs.length:Int)*low≤xs.sum ∧ xs.sum≤(xs.length:Int)*high := by
  induction xs with
  | nil => simp only[List.length_nil,List.sum_nil,Int.natCast_zero,Int.zero_mul,le_refl,and_self]
  | cons a xs ih =>
    have ha:=h a List.mem_cons_self
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    simp only[List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    constructor <;> nlinarith only[ha.1,ha.2,ht.1,ht.2]

theorem plan_left_inv (p w : List Int) (s l r v : Int) (hl:l<s)
    (h:StreetlightPlanFacts p w s l r l v) :
    ∃ e c,StreetlightPlanFacts p w s (l+1) r e c ∧
      v=c+(Znth e p 0-Znth l p 0)*(w.sum-(sublist (l+1) (r+1) w).sum) := by
  cases h with
  | initial hs hw => omega
  | left l r e c hl hs hr hp => exact ⟨e,c,hp,rfl⟩
  | right l r e c hl hs hr hp => omega

theorem plan_right_inv (p w : List Int) (s l r v : Int) (hr:s<r)
    (h:StreetlightPlanFacts p w s l r r v) :
    ∃ e c,StreetlightPlanFacts p w s l (r-1) e c ∧
      v=c+(Znth r p 0-Znth e p 0)*(w.sum-(sublist l r w).sum) := by
  cases h with
  | initial hs hw => omega
  | left l r e c hl hs hr hp => omega
  | right l r e c hl hs hr hp => exact ⟨e,c,hp,rfl⟩

theorem left_entry_lower (p w : List Int) (s l r v c : Int)
    (h:StreetlightLeftEntryCorrectFacts p w s l r v) (hp:StreetlightPlanFacts p w s l r l c) : v≤c := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨hl,hm⟩|⟨rfl,hr,rfl⟩
  · have he:=plan_initial_only p w _ _ c hp;omega
  · exact ((min_identity _ v).mp hm).2 c hp
  · cases hp <;> omega

theorem right_entry_lower (p w : List Int) (s l r v c : Int)
    (h:StreetlightRightEntryCorrectFacts p w s l r v) (hp:StreetlightPlanFacts p w s l r r c) : v≤c := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨hr,hm⟩|⟨hl,rfl,rfl⟩
  · have he:=plan_initial_only p w _ _ c hp;omega
  · exact ((min_identity _ v).mp hm).2 c hp
  · cases hp <;> omega

theorem endpoint_initial (p w : List Int) (s : Int) (hs:0≤s ∧ s<Zlength p) (hw:Zlength w=Zlength p) :
    StreetlightEndpointMinimumFacts p w s s s s 0 := by
  apply (min_identity _ 0).mpr
  exact ⟨StreetlightPlanFacts.initial hs hw,fun c hc=>by have he:=plan_initial_only p w s s c hc;omega⟩

theorem left_entry_finite (p w : List Int) (s l r v : Int) (hs:0≤s ∧ s<Zlength p) (hw:Zlength w=Zlength p)
    (h:StreetlightLeftEntryCorrectFacts p w s l r v) (hv:v<2147483647) :
    StreetlightEndpointMinimumFacts p w s l r l v := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨hl,hm⟩|⟨hl,hr,he⟩
  · exact endpoint_initial p w _ hs hw
  · exact hm
  · omega

theorem right_entry_finite (p w : List Int) (s l r v : Int) (hs:0≤s ∧ s<Zlength p) (hw:Zlength w=Zlength p)
    (h:StreetlightRightEntryCorrectFacts p w s l r v) (hv:v<2147483647) :
    StreetlightEndpointMinimumFacts p w s l r r v := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨hr,hm⟩|⟨hl,hr,he⟩
  · exact endpoint_initial p w _ hs hw
  · exact hm
  · omega

theorem adjacent_monotone (p : List Int) (i j : Int) (hi:0≤i) (hij:i≤j) (hj:j<Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0) : Znth i p 0≤Znth j p 0 := by
  have aux : ∀ d : Nat,∀ i j : Int,0≤i → j<Zlength p → j=i+(d:Int) → Znth i p 0≤Znth j p 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hi hj he
      have h:j=i:=by omega
      rw[h]
    | succ d ih =>
      intro i j hi hj he
      have hstep:=hadj i (by omega)
      have ht:=ih (i+1) j (by omega) hj (by omega)
      omega
  exact aux (j-i).toNat i j hi hj (by omega)

theorem pointwise_mem (xs : List Int) (P : Int → Prop) (h:∀ k,0≤k ∧ k<Zlength xs → P (Znth k xs 0)) :
    ∀ x∈xs,P x := (Forall.iff_forall_mem.mp ((Forall_Znth P 0 xs).mpr h))

theorem slice_nonnegative (xs : List Int) (lo hi : Int) (h:∀ x∈xs,0≤x) : 0≤(sublist lo hi xs).sum := by
  apply List.sum_nonneg
  intro x hx
  exact h x (List.mem_of_mem_take (List.mem_of_mem_drop hx))

theorem slice_sum_bounds (xs : List Int) (lo hi : Int) (h:∀ x∈xs,0≤x) :
    0≤(sublist lo hi xs).sum ∧ (sublist lo hi xs).sum≤xs.sum := by
  refine ⟨slice_nonnegative xs lo hi h,?_⟩
  have hs:(sublist lo hi xs).Sublist xs:= (List.drop_sublist _ _).trans (List.take_sublist _ _)
  exact hs.sum_le_sum h

theorem remaining_bounds (xs : List Int) (lo hi : Int) (h:∀ k,0≤k ∧ k<Zlength xs → 1≤Znth k xs 0 ∧ Znth k xs 0≤100) :
    0≤xs.sum-(sublist lo hi xs).sum ∧ xs.sum-(sublist lo hi xs).sum≤xs.sum := by
  have hm:=pointwise_mem xs (fun x=>1≤x ∧ x≤100) h
  have hb:=slice_sum_bounds xs lo hi (fun x hx=>by have he:=hm x hx;omega)
  omega

theorem plan_cost_bounds (p w : List Int) (s l r e v : Int)
    (hp:∀ k,0≤k ∧ k<Zlength p → 0≤Znth k p 0 ∧ Znth k p 0≤8000)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hw:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (ht:w.sum≤5000) (h:StreetlightPlanFacts p w s l r e v) :
    0≤v ∧ v≤(r-l)*40000000 := by
  induction h with
  | initial hs hw => simp only[Int.sub_self,Int.zero_mul,le_refl,and_self]
  | left l r e c hl hs hr hc ih =>
    have hb:=plan_interval p w s (l+1) r e c hc
    have he:0≤e ∧ e<Zlength p:=by rcases hb.2.2 with h|h <;> omega
    have pel:=hp l (by omega);have pee:=hp e he
    have hm:=adjacent_monotone p l e hl (by rcases hb.2.2 with h|h <;> omega) he.2 hadj
    have hrem:=remaining_bounds w (l+1) (r+1) hw
    constructor <;> nlinarith only[ih.1,ih.2,pel.1,pel.2,pee.1,pee.2,hm,hrem.1,hrem.2,ht]
  | right l r e c hl hs hr hc ih =>
    have hb:=plan_interval p w s l (r-1) e c hc
    have he:0≤e ∧ e<Zlength p:=by rcases hb.2.2 with h|h <;> omega
    have per:=hp r (by omega);have pee:=hp e he
    have hm:=adjacent_monotone p e r he.1 (by rcases hb.2.2 with h|h <;> omega) hr hadj
    have hrem:=remaining_bounds w l r hw
    constructor <;> nlinarith only[ih.1,ih.2,per.1,per.2,pee.1,pee.2,hm,hrem.1,hrem.2,ht]

theorem endpoint_extend_left (p w : List Int) (s l r lv rv best : Int)
    (hl:0≤l) (hs:l<s ∧ s≤r) (hr:r<Zlength p) (hw:Zlength w=Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hremain:0≤w.sum-(sublist (l+1) (r+1) w).sum)
    (hlv:StreetlightLeftEntryCorrectFacts p w s (l+1) r lv)
    (hrv:StreetlightRightEntryCorrectFacts p w s (l+1) r rv)
    (hfinite:best<2147483647)
    (hbl:lv<2147483647 → best≤lv+(Znth (l+1) p 0-Znth l p 0)*(w.sum-(sublist (l+1) (r+1) w).sum))
    (hbr:rv<2147483647 → best≤rv+(Znth r p 0-Znth l p 0)*(w.sum-(sublist (l+1) (r+1) w).sum))
    (hsel:(lv<2147483647 ∧ best=lv+(Znth (l+1) p 0-Znth l p 0)*(w.sum-(sublist (l+1) (r+1) w).sum)) ∨
      (rv<2147483647 ∧ best=rv+(Znth r p 0-Znth l p 0)*(w.sum-(sublist (l+1) (r+1) w).sum))) :
    StreetlightEndpointMinimumFacts p w s l r l best := by
  apply (min_identity _ best).mpr
  have hstart:0≤s ∧ s<Zlength p:=by omega
  constructor
  · rcases hsel with ⟨hf,rfl⟩|⟨hf,rfl⟩
    · have hp:=((min_identity _ lv).mp (left_entry_finite p w s (l+1) r lv hstart hw hlv hf)).1
      exact StreetlightPlanFacts.left l r (l+1) lv hl hs hr hp
    · have hp:=((min_identity _ rv).mp (right_entry_finite p w s (l+1) r rv hstart hw hrv hf)).1
      exact StreetlightPlanFacts.left l r r rv hl hs hr hp
  · intro c hc
    rcases plan_left_inv p w s l r c hs.1 hc with ⟨e,old,hp,rfl⟩
    rcases (plan_interval p w s (l+1) r e old hp).2.2 with he|he
    <;> rw[he] at hp ⊢
    · have ho:=left_entry_lower p w s (l+1) r lv old hlv hp
      by_cases hf:lv<2147483647
      · have hb:=hbl hf;omega
      · have hd:=adjacent_monotone p l (l+1) hl (by omega) (by omega) hadj
        have hd0:=mul_nonneg (sub_nonneg.mpr hd) hremain
        omega
    · have ho:=right_entry_lower p w s (l+1) r rv old hrv hp
      by_cases hf:rv<2147483647
      · have hb:=hbr hf;omega
      · have hd:=adjacent_monotone p l r hl (by omega) hr hadj
        have hd0:=mul_nonneg (sub_nonneg.mpr hd) hremain
        omega

theorem endpoint_extend_right (p w : List Int) (s l r lv rv best : Int)
    (hl:0≤l) (hs:l≤s ∧ s<r) (hr:r<Zlength p) (hw:Zlength w=Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hremain:0≤w.sum-(sublist l r w).sum)
    (hlv:StreetlightLeftEntryCorrectFacts p w s l (r-1) lv)
    (hrv:StreetlightRightEntryCorrectFacts p w s l (r-1) rv)
    (hfinite:best<2147483647)
    (hbl:lv<2147483647 → best≤lv+(Znth r p 0-Znth l p 0)*(w.sum-(sublist l r w).sum))
    (hbr:rv<2147483647 → best≤rv+(Znth r p 0-Znth (r-1) p 0)*(w.sum-(sublist l r w).sum))
    (hsel:(lv<2147483647 ∧ best=lv+(Znth r p 0-Znth l p 0)*(w.sum-(sublist l r w).sum)) ∨
      (rv<2147483647 ∧ best=rv+(Znth r p 0-Znth (r-1) p 0)*(w.sum-(sublist l r w).sum))) :
    StreetlightEndpointMinimumFacts p w s l r r best := by
  apply (min_identity _ best).mpr
  have hstart:0≤s ∧ s<Zlength p:=by omega
  constructor
  · rcases hsel with ⟨hf,rfl⟩|⟨hf,rfl⟩
    · have hp:=((min_identity _ lv).mp (left_entry_finite p w s l (r-1) lv hstart hw hlv hf)).1
      exact StreetlightPlanFacts.right l r l lv hl hs hr hp
    · have hp:=((min_identity _ rv).mp (right_entry_finite p w s l (r-1) rv hstart hw hrv hf)).1
      exact StreetlightPlanFacts.right l r (r-1) rv hl hs hr hp
  · intro c hc
    rcases plan_right_inv p w s l r c hs.2 hc with ⟨e,old,hp,rfl⟩
    rcases (plan_interval p w s l (r-1) e old hp).2.2 with he|he
    <;> rw[he] at hp ⊢
    · have ho:=left_entry_lower p w s l (r-1) lv old hlv hp
      by_cases hf:lv<2147483647
      · have hb:=hbl hf;omega
      · have hd:=adjacent_monotone p l r hl (by omega) hr hadj
        have hd0:=mul_nonneg (sub_nonneg.mpr hd) hremain
        omega
    · have ho:=right_entry_lower p w s l (r-1) rv old hrv hp
      by_cases hf:rv<2147483647
      · have hb:=hbr hf;omega
      · have hd:=adjacent_monotone p (r-1) r (by omega) (by omega) hr hadj
        have hd0:=mul_nonneg (sub_nonneg.mpr hd) hremain
        omega

theorem shape_update (t : List (List Int)) (n row col value : Int) (d : List Int)
    (h:StreetlightTableShape t n) (hr:0≤row ∧ row<n) :
    StreetlightTableShape (replace_Znth row (replace_Znth col value (Znth row t d)) t) n := by
  refine ⟨by rw[Zlength_replace_Znth];exact h.1,?_⟩
  intro k hk
  by_cases he:k=row
  · subst k
    rw[Znth_replace_Znth_Same [] t row _ (by rw[h.1];exact hr),Zlength_replace_Znth,
      Znth_indep t row d [] (by rw[h.1];exact hr)]
    exact h.2 row hr
  · rw[Znth_replace_Znth_Diff [] t row k _ (by rw[h.1];exact hr) (by rw[h.1];exact hk) (by omega)]
    exact h.2 k hk

theorem cell_update_same (t : List (List Int)) (n row col value : Int) (d : List Int)
    (h:StreetlightTableShape t n) (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n) :
    Znth col (Znth row (replace_Znth row (replace_Znth col value (Znth row t d)) t) []) 0=value := by
  rw[Znth_replace_Znth_Same [] t row _ (by rw[h.1];exact hr),Znth_indep t row d [] (by rw[h.1];exact hr)]
  exact Znth_replace_Znth_Same 0 (Znth row t []) col value (by rw[h.2 row hr];exact hc)

theorem cell_update_other (t : List (List Int)) (n row col value i j : Int) (d : List Int)
    (h:StreetlightTableShape t n) (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n) (hi:0≤i ∧ i<n) (hj:0≤j ∧ j<n) (hne:i≠row ∨ j≠col) :
    Znth j (Znth i (replace_Znth row (replace_Znth col value (Znth row t d)) t) []) 0=Znth j (Znth i t []) 0 := by
  by_cases he:i=row
  · subst i
    rw[Znth_replace_Znth_Same [] t row _ (by rw[h.1];exact hr),Znth_indep t row d [] (by rw[h.1];exact hr)]
    exact Znth_replace_Znth_Diff 0 (Znth row t []) col j value (by rw[h.2 row hr];exact hc) (by rw[h.2 row hr];exact hj) (by rcases hne with h|h <;> omega)
  · rw[Znth_replace_Znth_Diff [] t row i _ (by rw[h.1];exact hr) (by rw[h.1];exact hi) (by omega)]

theorem slice_length {A : Type} (xs : List A) (lo hi : Int) (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) :
    Zlength (sublist lo hi xs)=hi-lo := ListLib.Zlength_sublist lo hi xs hl hh

theorem nth_map {A B : Type} (f : A → B) (xs : List A) (i : Int) (d : A) (e : B) (hi : 0 ≤ i ∧ i < Zlength xs) :
    Znth i (xs.map f) e=f (Znth i xs d) := ListLib.Znth_map f xs i d e hi

theorem nth_app_left {A : Type} (xs ys : List A) (i : Int) (d : A) (hi : 0 ≤ i ∧ i < Zlength xs) :
    Znth i (xs++ys) d=Znth i xs d := ListLib.app_Znth1 d xs ys i hi

theorem shape_forall (t : List (List Int)) (n : Int) :
    StreetlightTableShape t n ↔ Zlength t=n ∧ Forall (Eq n) (t.map StreetlightRowLength) := by
  rw[Forall_Znth (Eq n) 0 (t.map StreetlightRowLength)]
  have hlen:Zlength (t.map StreetlightRowLength)=Zlength t:=congrArg Int.ofNat (List.length_map (f:=StreetlightRowLength))
  constructor
  · rintro ⟨ht,hr⟩
    refine ⟨ht,?_⟩
    intro i hi
    rw[hlen] at hi
    rw[nth_map StreetlightRowLength t i [] 0 hi]
    exact (hr i (by omega)).symm
  · rintro ⟨ht,hr⟩
    refine ⟨ht,?_⟩
    intro i hi
    have he:=hr i (by rw[hlen,ht];exact hi)
    rw[nth_map StreetlightRowLength t i [] 0 (by rw[ht];exact hi)] at he
    exact he.symm

theorem inf_rows_equiv (t : List (List Int)) (n rows : Int) (hrows:0≤rows ∧ rows≤n) (hshape:StreetlightTableShape t n) :
    StreetlightInfRowsFacts t n rows ↔ StreetlightInfRows t n rows := by
  unfold StreetlightInfRowsFacts StreetlightInfRows
  rw[Forall_Znth (Forall (Eq 2147483647)) [] (sublist 0 rows t)]
  have hlen:=slice_length t 0 rows (by omega) (by rw[hshape.1];exact hrows.2)
  simp only[Int.sub_zero] at hlen
  constructor
  · rintro ⟨ht,hv⟩ row hr
    rw[Znth_sublist [] 0 row rows t (by omega) (by omega),Int.add_zero]
    apply (Forall_Znth (Eq 2147483647) 0 (Znth row t [])).mpr
    intro col hc
    have hrow:=hshape.2 row (by omega)
    exact (hv row col (by omega) (by omega)).symm
  · intro hv
    refine ⟨hshape,?_⟩
    intro row col hr hc
    have he:=hv row (by omega)
    rw[Znth_sublist [] 0 row rows t (by omega) (by omega),Int.add_zero] at he
    exact ((Forall_Znth (Eq 2147483647) 0 (Znth row t [])).mp he col (by rw[hshape.2 row (by omega)];exact hc)).symm

theorem inf_progress_equiv (t : List (List Int)) (n row col : Int)
    (hr:0≤row ∧ row<n) (hc:0≤col ∧ col≤n) (hshape:StreetlightTableShape t n) :
    StreetlightInfProgressFacts t n row col ↔ StreetlightInfProgress t n row col := by
  unfold StreetlightInfProgressFacts StreetlightInfProgress
  rw[inf_rows_equiv t n row (by omega) hshape,Forall_Znth (Eq 2147483647) 0 (sublist 0 col (Znth row t []))]
  have hlen:=slice_length (Znth row t []) 0 col (by omega) (by rw[hshape.2 row hr];exact hc.2)
  simp only[Int.sub_zero] at hlen
  constructor
  · rintro ⟨hd,hv⟩
    refine ⟨hd,?_⟩
    intro k hk
    rw[Znth_sublist 0 0 k col (Znth row t []) (by omega) (by omega),Int.add_zero]
    exact (hv k (by omega)).symm
  · rintro ⟨hd,hv⟩
    refine ⟨hd,?_⟩
    intro k hk
    have he:=hv k (by omega)
    rw[Znth_sublist 0 0 k col (Znth row t []) (by omega) (by omega),Int.add_zero] at he
    exact he.symm

theorem prefix_init (w : List Int) : StreetlightPrefixProgressFacts w [0] 0 := by
  refine ⟨rfl,?_⟩
  intro k hk
  have he:k=0:=by omega
  subst k
  simp only[sublist,Int.toNat_zero,List.take_zero,List.drop_zero,List.sum_nil,Znth0_cons]

theorem prefix_step (w pref : List Int) (i : Int) (hi:0≤i ∧ i<Zlength w)
    (h:StreetlightPrefixProgressFacts w pref i) :
    StreetlightPrefixProgressFacts w (pref++[Znth i pref 0+Znth i w 0]) (i+1) := by
  have hlen:=h.1
  refine ⟨by simp only[Zlength_app,Zlength_cons,Zlength_nil];omega,?_⟩
  intro k hk
  by_cases he:k≤i
  · rw[nth_app_left pref _ k 0 (by omega)]
    exact h.2 k ⟨hk.1,he⟩
  · have hek:k=Zlength pref:=by omega
    have hei:k=i+1:=by omega
    rw[hek,app_Znth2 0 pref _ _ (le_refl _),Int.sub_self,Znth0_cons,h.1]
    rw[sublist_split 0 (i+1) i w (by omega) (by omega),sublist_single 0 i w hi,List.sum_append,List.sum_cons,List.sum_nil,Int.add_zero,h.2 i (by omega)]

theorem prefix_total (w pref : List Int) (h:StreetlightPrefixProgress w pref (Zlength w)) :
    Znth (Zlength w) pref 0=w.sum := by
  rw[h (Zlength w) ⟨Int.ofNat_nonneg _,le_refl _⟩,sublist_self w (Zlength w) rfl]

theorem prefix_difference (w pref : List Int) (lo hi n : Int) (hn:n=Zlength w)
    (h:StreetlightPrefixProgress w pref n) (hl:0≤lo ∧ lo≤hi) (hh:hi≤n) :
    Znth hi pref 0-Znth lo pref 0=(sublist lo hi w).sum := by
  rw[h hi (by omega),h lo (by omega),sublist_split 0 hi lo w (by omega) (by omega),List.sum_append]
  omega

theorem prefix_bounds (w pref : List Int) (done : Int) (hd:0≤done ∧ done≤Zlength w) (hlen:Zlength w≤50)
    (hw:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (hp:StreetlightPrefixProgressFacts w pref done) :
    Forall (fun x=>0≤x) pref ∧ Forall (fun x=>x≤5000) pref := by
  have hplen:=hp.1
  have hm:=pointwise_mem w (fun x=>1≤x ∧ x≤100) hw
  have ht:=sum_bounds w 1 100 hm
  have ht':w.sum≤5000:=by change (w.length:Int)≤50 at hlen;nlinarith only[ht.2,hlen]
  have hs:∀ k,0≤k ∧ k<Zlength pref → 0≤Znth k pref 0 ∧ Znth k pref 0≤5000:=by
    intro k hk
    rw[hp.2 k (by omega)]
    have he:=slice_sum_bounds w 0 k (fun x hx=>by have ha:=hm x hx;omega)
    omega
  exact ⟨(Forall_Znth _ 0 pref).mpr (fun k hk=>(hs k hk).1),(Forall_Znth _ 0 pref).mpr (fun k hk=>(hs k hk).2)⟩

theorem lengths_equiv (p w : List Int) (lt rt : List (List Int)) (n s len : Int)
    (hw:Zlength w=Zlength p) (hlt:StreetlightTableShape lt n) (hrt:StreetlightTableShape rt n) :
    StreetlightLengthsDoneFacts p w lt rt n s len ↔ StreetlightLengthsDone p w lt rt n s len := by
  constructor
  · intro h k l r hk he hl hr hs
    exact (interval_equiv p w lt rt s l r hw).mp (h.2.2 k l r hk he hl hr hs)
  · intro h
    refine ⟨hlt,hrt,?_⟩
    intro k l r hk he hl hr hs
    exact (interval_equiv p w lt rt s l r hw).mpr (h k l r hk he hl hr hs)

theorem left_progress_equiv (p w : List Int) (lt rt : List (List Int)) (n s len left : Int)
    (hw:Zlength w=Zlength p) (hlt:StreetlightTableShape lt n) (hrt:StreetlightTableShape rt n) :
    StreetlightLeftProgressFacts p w lt rt n s len left ↔ StreetlightLeftProgress p w lt rt n s len left := by
  unfold StreetlightLeftProgressFacts StreetlightLeftProgress
  rw[lengths_equiv p w lt rt n s len hw hlt hrt]
  constructor
  · rintro ⟨hd,hp⟩
    exact ⟨hd,fun l r hl he hr hs=>(interval_equiv p w lt rt s l r hw).mp (hp l r hl he hr hs)⟩
  · rintro ⟨hd,hp⟩
    exact ⟨hd,fun l r hl he hr hs=>(interval_equiv p w lt rt s l r hw).mpr (hp l r hl he hr hs)⟩

theorem ready_equiv (p w : List Int) (lt rt : List (List Int)) (n s len left : Int)
    (hw:Zlength w=Zlength p) (hlt:StreetlightTableShape lt n) (hrt:StreetlightTableShape rt n) :
    StreetlightLeftEndpointReadyFacts p w lt rt n s len left ↔ StreetlightLeftEndpointReady p w lt rt n s len left := by
  unfold StreetlightLeftEndpointReadyFacts StreetlightLeftEndpointReady
  rw[left_progress_equiv p w lt rt n s len left hw hlt hrt,left_entry_equiv p w s left (left+len-1) _ hw]

theorem final_equiv (p w : List Int) (lt rt : List (List Int)) (s a b : Int) (hw:Zlength w=Zlength p) :
    StreetlightFinalCandidatesFacts p w lt rt s a b ↔ StreetlightFinalCandidates p w lt rt s a b := by
  unfold StreetlightFinalCandidatesFacts StreetlightFinalCandidates
  dsimp only
  rw[left_entry_equiv p w s 0 (Zlength p-1) a hw,right_entry_equiv p w s 0 (Zlength p-1) b hw,minimum_equiv p w s (min a b) hw]

theorem range_split (lo mid hi : Int) (hl:lo≤mid) (hh:mid≤hi) :
    SumLib.Zrange lo hi=SumLib.Zrange lo mid++SumLib.Zrange mid hi := by
  unfold SumLib.Zrange
  have he:(hi-lo).toNat=(mid-lo).toNat+(hi-mid).toNat:=by omega
  rw[he,SumLib.Zrange_aux_app]
  congr 1
  congr 1
  change lo+((mid-lo).toNat:Int)=mid
  omega

theorem range_nil (x : Int) : SumLib.Zrange x x=[] := by
  simp only[SumLib.Zrange,Int.sub_self,Int.toNat_zero,SumLib.Zrange_aux]

theorem range_single (x : Int) : SumLib.Zrange x (x+1)=[x] := by
  unfold SumLib.Zrange
  rw[show x+1-x=1 by omega]
  rfl

theorem range_cons (lo hi : Int) (h:lo<hi) : SumLib.Zrange lo hi=lo::SumLib.Zrange (lo+1) hi := by
  rw[range_split lo (lo+1) hi (by omega) (by omega),range_single]
  rfl

theorem range_snoc (lo hi : Int) (h:lo≤hi) : SumLib.Zrange lo (hi+1)=SumLib.Zrange lo hi++[hi] := by
  rw[range_split lo hi (hi+1) h (by omega),range_single]

theorem sum_index_range (w : List Int) (lo hi : Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength w) :
    ((SumLib.Zrange lo hi).map (fun i=>Znth i w 0)).sum=(sublist lo hi w).sum := by
  have aux:∀ n : Nat,∀ lo : Int,0≤lo → lo+(n:Int)≤Zlength w →
      ((SumLib.Zrange lo (lo+(n:Int))).map (fun i=>Znth i w 0)).sum=(sublist lo (lo+(n:Int)) w).sum := by
    intro n
    induction n with
    | zero =>
      intro lo hl hh
      simp only[Int.natCast_zero,Int.add_zero,range_nil,List.map_nil,List.sum_nil,sublist,List.drop_take_self]
    | succ n ih =>
      intro lo hl hh
      simp only[Nat.cast_add,Nat.cast_one] at hh ⊢
      rw[range_cons lo (lo+(n+1:Int)) (by omega)]
      have he:lo+(n+1:Int)=(lo+1)+(n:Int):=by omega
      rw[he,List.map_cons,List.sum_cons,ih (lo+1) (by omega) (by omega)]
      rw[sublist_split lo ((lo+1)+(n:Int)) (lo+1) w (by omega) (by omega),sublist_single 0 lo w (by omega)]
      simp only[List.sum_append,List.sum_cons,List.sum_nil,Int.add_zero]
  have he:hi=lo+((hi-lo).toNat:Int):=by omega
  rw[he]
  exact aux (hi-lo).toNat lo hl.1 (by omega)

theorem unvisited_indices (w : List Int) (l r : Int) (hl:0≤l ∧ l≤r) (hr:r<Zlength w) :
    StreetlightUnvisitedPower w l r=
      (((SumLib.Zrange 0 l)++(SumLib.Zrange (r+1) (Zlength w))).map (fun i=>Znth i w 0)).sum := by
  rw[List.map_append,List.sum_append,sum_index_range w 0 l (by omega) (by omega),sum_index_range w (r+1) (Zlength w) (by omega) (by omega)]
  have he:=sublist_split 0 (Zlength w) l w (by omega) (by omega)
  rw[sublist_self w (Zlength w) rfl,sublist_split l (Zlength w) (r+1) w (by omega) (by omega)] at he
  have hs:=congrArg List.sum he
  simp only[List.sum_append] at hs
  unfold StreetlightUnvisitedPower
  omega

theorem weighted_sum_inclusion (weight : Int → Int) (needed pending : List Int)
    (hd:needed.Nodup) (hi:needed⊆pending) (hw:∀ i∈pending,0≤weight i) :
    (needed.map weight).sum≤(pending.map weight).sum := by
  rcases hd.subperm hi with ⟨mid,hperm,hsub⟩
  rw[←(hperm.map weight).sum_eq]
  apply (hsub.map weight).sum_le_sum
  intro x hx
  rcases List.mem_map.mp hx with ⟨i,hi,rfl⟩
  exact hw i hi

theorem unvisited_covered (w : List Int) (l r : Int) (pending : List Int)
    (hl:0≤l ∧ l≤r) (hr:r<Zlength w)
    (hv:∀ i∈pending,0≤i ∧ i<Zlength w)
    (hc:∀ i,0≤i ∧ i<Zlength w → i<l ∨ r<i → i∈pending)
    (hw:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100) :
    0≤StreetlightUnvisitedPower w l r ∧ StreetlightUnvisitedPower w l r≤(pending.map (fun i=>Znth i w 0)).sum := by
  refine ⟨(remaining_bounds w l (r+1) hw).1,?_⟩
  rw[unvisited_indices w l r hl hr]
  apply weighted_sum_inclusion
  · apply List.nodup_append.mpr
    refine ⟨SumLib.NoDup_Zrange 0 l,SumLib.NoDup_Zrange (r+1) (Zlength w),?_⟩
    intro i hi j hj he
    subst j
    have ha:=(SumLib.In_Zrange 0 l i).mpr hi
    have hb:=(SumLib.In_Zrange (r+1) (Zlength w) i).mpr hj
    omega
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · have hb:=(SumLib.In_Zrange 0 l i).mpr hi;exact hc i (by omega) (Or.inl hb.2)
    · have hb:=(SumLib.In_Zrange (r+1) (Zlength w) i).mpr hi;exact hc i (by omega) (Or.inr (by omega))
  · intro i hi;have he:=hw i (hv i hi);omega

theorem unvisited_left_step (w : List Int) (l r : Int) (hl:1≤l ∧ l≤r) (hr:r<Zlength w) :
    StreetlightUnvisitedPower w (l-1) r=StreetlightUnvisitedPower w l r-Znth (l-1) w 0 := by
  unfold StreetlightUnvisitedPower
  rw[sublist_split (l-1) (r+1) l w (by omega) (by omega),List.sum_append]
  have he:=sublist_single 0 (l-1) w (by omega)
  rw[show l-1+1=l by omega] at he
  rw[he,List.sum_cons,List.sum_nil,Int.add_zero]
  omega

theorem unvisited_right_step (w : List Int) (l r : Int) (hl:0≤l ∧ l≤r) (hr:r+1<Zlength w) :
    StreetlightUnvisitedPower w l (r+1)=StreetlightUnvisitedPower w l r-Znth (r+1) w 0 := by
  unfold StreetlightUnvisitedPower
  rw[sublist_split l (r+1+1) (r+1) w (by omega) (by omega),List.sum_append,sublist_single 0 (r+1) w (by omega),List.sum_cons,List.sum_nil,Int.add_zero]
  omega

theorem unvisited_start (w : List Int) (s : Int) (hs:0≤s ∧ s<Zlength w) :
    StreetlightUnvisitedPower w s s=w.sum-Znth s w 0 := by
  unfold StreetlightUnvisitedPower
  rw[sublist_single 0 s w hs,List.sum_cons,List.sum_nil,Int.add_zero]

theorem travel_append (p : List Int) (front back : List (Int × Int)) (current : Int)
    (hf:StreetlightTravelAllowed p current front)
    (hb:StreetlightTravelAllowed p (front.foldl (fun _ move=>move.1) current) back) :
    StreetlightTravelAllowed p current (front++back) := by
  induction front generalizing current with
  | nil => exact hb
  | cons move front ih =>
    rcases move with ⟨next,duration⟩
    rw[List.cons_append,travel_cons]
    exact ⟨(travel_cons p current next duration front).mp hf|>.1,ih next ((travel_cons p current next duration front).mp hf).2 hb⟩

theorem walk_endpoint (w : List Int) (moves : List (Int × Int)) (state : (Int × Int) × Int) :
    (moves.foldl (StreetlightWalkStep w) state).1.1=moves.foldl (fun _ move=>move.1) state.1.1 := by
  induction moves generalizing state with
  | nil => rfl
  | cons move moves ih => exact ih _

theorem extend_left_to (p w : List Int) (s l r e cost target : Int)
    (hw:Zlength w=Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hweight:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (hp:StreetlightPlanFacts p w s l r e cost) (ht:0≤target ∧ target<l) :
    ∃ final,StreetlightPlanFacts p w s target r target final ∧
      final≤cost+|Znth e p 0-Znth target p 0| *StreetlightUnvisitedPower w l r := by
  have hb:=plan_interval p w s l r e cost hp
  have hep:l≤e ∧ e≤r:=by rcases hb.2.2 with h|h <;> omega
  have hm:=adjacent_monotone p (l-1) e (by omega) (by omega) (by omega) hadj
  have htm:=adjacent_monotone p target (l-1) ht.1 (by omega) (by omega) hadj
  let next:=cost+(Znth e p 0-Znth (l-1) p 0)*StreetlightUnvisitedPower w l r
  have hchild:StreetlightPlanFacts p w s (l-1+1) r e cost:=by simpa only[Int.sub_add_cancel] using hp
  have hstep:=StreetlightPlanFacts.left (l-1) r e cost (by omega) (by omega) hb.2.1.2 hchild
  simp only[Int.sub_add_cancel] at hstep
  change StreetlightPlanFacts p w s (l-1) r (l-1) next at hstep
  by_cases he:target=l-1
  · subst target
    refine ⟨next,hstep,?_⟩
    rw[abs_of_nonneg (sub_nonneg.mpr hm)]
  · rcases extend_left_to p w s (l-1) r (l-1) next target hw hadj hweight hstep (by omega) with ⟨final,hfinal,hbound⟩
    refine ⟨final,hfinal,?_⟩
    rw[abs_of_nonneg (sub_nonneg.mpr htm),unvisited_left_step w l r (by omega) (by omega)] at hbound
    have het:Znth target p 0≤Znth e p 0:=le_trans htm hm
    rw[abs_of_nonneg (sub_nonneg.mpr het)]
    have hw0:=hweight (l-1) (by omega)
    dsimp only[next] at hbound
    nlinarith only[hbound,htm,hw0.1]
termination_by (l-target).toNat
decreasing_by omega

theorem extend_right_to (p w : List Int) (s l r e cost target : Int)
    (hw:Zlength w=Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hweight:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (hp:StreetlightPlanFacts p w s l r e cost) (ht:r<target ∧ target<Zlength p) :
    ∃ final,StreetlightPlanFacts p w s l target target final ∧
      final≤cost+|Znth e p 0-Znth target p 0| *StreetlightUnvisitedPower w l r := by
  have hb:=plan_interval p w s l r e cost hp
  have hep:l≤e ∧ e≤r:=by rcases hb.2.2 with h|h <;> omega
  have hm:=adjacent_monotone p e (r+1) (by omega) (by omega) (by omega) hadj
  have hmt:=adjacent_monotone p (r+1) target (by omega) (by omega) ht.2 hadj
  let next:=cost+(Znth (r+1) p 0-Znth e p 0)*StreetlightUnvisitedPower w l r
  have hchild:StreetlightPlanFacts p w s l (r+1-1) e cost:=by simpa only[Int.add_sub_cancel] using hp
  have hstep:=StreetlightPlanFacts.right l (r+1) e cost hb.1.1 (by omega) (by omega) hchild
  change StreetlightPlanFacts p w s l (r+1) (r+1) next at hstep
  by_cases he:target=r+1
  · subst target
    refine ⟨next,hstep,?_⟩
    rw[abs_of_nonpos (sub_nonpos.mpr hm)]
    dsimp only[next]
    ring_nf
    exact le_refl _
  · rcases extend_right_to p w s l (r+1) (r+1) next target hw hadj hweight hstep (by omega) with ⟨final,hfinal,hbound⟩
    refine ⟨final,hfinal,?_⟩
    rw[abs_of_nonpos (sub_nonpos.mpr hmt),unvisited_right_step w l r (by omega) (by omega)] at hbound
    have het:Znth e p 0≤Znth target p 0:=le_trans hm hmt
    rw[abs_of_nonpos (sub_nonpos.mpr het)]
    have hw0:=hweight (r+1) (by omega)
    dsimp only[next] at hbound
    nlinarith only[hbound,hmt,hw0.1]
termination_by (target-r).toNat
decreasing_by omega

theorem normalize_suffix (p w : List Int) (s : Int) (moves : List (Int × Int))
    (current actual l r e cost : Int) (hw:Zlength w=Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hweight:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (hv:∀ i∈moves.map Prod.fst,0≤i ∧ i<Zlength p)
    (ha:StreetlightTravelAllowed p current moves)
    (hc:∀ i,0≤i ∧ i<Zlength p → i<l ∨ r<i → i∈moves.map Prod.fst)
    (hp:StreetlightPlanFacts p w s l r e cost) (hcur:l≤current ∧ current≤r)
    (hpot:cost+|Znth e p 0-Znth current p 0| *StreetlightUnvisitedPower w l r≤actual) :
    ∃ fe fv,StreetlightPlanFacts p w s 0 (Zlength p-1) fe fv ∧
      fv≤(moves.foldl (StreetlightWalkStep w)
        ((current,((moves.map Prod.fst).map (fun i=>Znth i w 0)).sum),actual)).2 := by
  induction moves generalizing current actual l r e cost with
  | nil =>
    have hb:=plan_interval p w s l r e cost hp
    have hl:l=0:=by
      by_contra hn
      have hf:=hc (l-1) (by omega) (Or.inl (by omega))
      exact List.not_mem_nil hf
    have hr:r=Zlength p-1:=by
      by_contra hn
      have hf:=hc (r+1) (by omega) (Or.inr (by omega))
      exact List.not_mem_nil hf
    refine ⟨e,cost,by simpa only[hl,hr] using hp,?_⟩
    have hu:0≤StreetlightUnvisitedPower w l r:=(remaining_bounds w l (r+1) hweight).1
    have hz:=mul_nonneg (abs_nonneg (Znth e p 0-Znth current p 0)) hu
    dsimp only[List.foldl_nil,Prod.snd]
    omega
  | cons move moves ih =>
    rcases move with ⟨next,duration⟩
    have ht:=(travel_cons p current next duration moves).mp ha
    simp only[List.map_cons,Prod.fst] at hv hc
    have hn:=hv next List.mem_cons_self
    have hvt:∀ i∈moves.map Prod.fst,0≤i ∧ i<Zlength p:=fun i hi=>hv i (List.mem_cons_of_mem next hi)
    have hb:=plan_interval p w s l r e cost hp
    have hu:=unvisited_covered w l r (next::moves.map Prod.fst) (by omega) (by omega)
      (fun i hi=>by have he:=hv i hi;omega)
      (fun i hi ho=>hc i (by omega) ho) hweight
    let remaining:=((next::moves.map Prod.fst).map (fun i=>Znth i w 0)).sum
    change 0≤StreetlightUnvisitedPower w l r ∧ StreetlightUnvisitedPower w l r≤remaining at hu
    have hleg:cost+|Znth e p 0-Znth next p 0| *StreetlightUnvisitedPower w l r≤actual+duration*remaining:=by
      have htri:|(Znth e p 0-Znth current p 0)+(Znth current p 0-Znth next p 0)|≤|Znth e p 0-Znth current p 0|+|Znth current p 0-Znth next p 0|:=abs_add_le _ _
      rw[sub_add_sub_cancel] at htri
      have hprod:=mul_le_mul ht.1 hu.2 hu.1 (le_trans (abs_nonneg _) ht.1)
      have htriprod:=mul_le_mul_of_nonneg_right htri hu.1
      nlinarith only[hprod,htriprod,hpot]
    have hrest:remaining-Znth next w 0=((moves.map Prod.fst).map (fun i=>Znth i w 0)).sum:=by
      dsimp only[remaining]
      rw[List.map_cons,List.sum_cons]
      omega
    change ∃ fe fv,StreetlightPlanFacts p w s 0 (Zlength p-1) fe fv ∧
      fv≤(moves.foldl (StreetlightWalkStep w) ((next,remaining-Znth next w 0),actual+duration*remaining)).2
    rw[hrest]
    by_cases hl:next<l
    · rcases extend_left_to p w s l r e cost next hw hadj hweight hp ⟨hn.1,hl⟩ with ⟨nc,hnp,hnc⟩
      refine ih next (actual+duration*remaining) next r next nc hvt ht.2 ?_ hnp (by omega) ?_
      · intro i hi ho
        have hc':=hc i hi (by rcases ho with h|h <;> omega)
        rcases List.mem_cons.mp hc' with he|he
        · omega
        · exact he
      · simp only[sub_self,abs_zero,zero_mul,add_zero]
        omega
    · by_cases hr:r<next
      · rcases extend_right_to p w s l r e cost next hw hadj hweight hp ⟨hr,hn.2⟩ with ⟨nc,hnp,hnc⟩
        refine ih next (actual+duration*remaining) l next next nc hvt ht.2 ?_ hnp (by omega) ?_
        · intro i hi ho
          have hc':=hc i hi (by rcases ho with h|h <;> omega)
          rcases List.mem_cons.mp hc' with he|he
          · omega
          · exact he
        · simp only[sub_self,abs_zero,zero_mul,add_zero]
          omega
      · refine ih next (actual+duration*remaining) l r e cost hvt ht.2 ?_ hp (by omega) hleg
        intro i hi ho
        rcases List.mem_cons.mp (hc i hi ho) with he|he
        · omega
        · exact he

theorem canonical_realization (p w : List Int) (s l r e cost : Int) (hw:Zlength w=Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hp:StreetlightPlanFacts p w s l r e cost) :
    ∃ moves : List (Int × Int),
      ((SumLib.Zrange l s)++(SumLib.Zrange (s+1) (r+1))).Perm (moves.map Prod.fst) ∧
      StreetlightTravelAllowed p s moves ∧
      moves.foldl (StreetlightWalkStep w) ((s,w.sum-Znth s w 0),0)=((e,StreetlightUnvisitedPower w l r),cost) := by
  induction hp with
  | initial hs hw =>
    refine ⟨[],?_,?_,?_⟩
    · simp only[range_nil,List.nil_append,List.map_nil,List.Perm.refl]
    · intro leg hleg;exact False.elim (List.not_mem_nil hleg)
    · rw[unvisited_start w s (by omega)]
      rfl
  | left l r e cost hl hs hr hp ih =>
    rcases ih with ⟨moves,hperm,htravel,hrun⟩
    have hb:=plan_interval p w s (l+1) r e cost hp
    have hep:l+1≤e ∧ e≤r:=by rcases hb.2.2 with h|h <;> omega
    have hm:=adjacent_monotone p l e hl (by omega) (by omega) hadj
    have hend:=congrArg (fun st : (Int × Int) × Int=>st.1.1) hrun
    dsimp only at hend
    rw[walk_endpoint] at hend
    refine ⟨moves++[(l,|Znth e p 0-Znth l p 0|)],?_,?_,?_⟩
    · rw[range_cons l s hs.1,List.cons_append,List.map_append,List.map_cons,List.map_nil]
      exact (List.Perm.cons l hperm).trans (@List.perm_append_comm Int [l] (moves.map Prod.fst))
    · apply travel_append p moves _ s htravel
      rw[hend,travel_cons]
      refine ⟨le_refl _,?_⟩
      intro leg hleg;exact False.elim (List.not_mem_nil hleg)
    · rw[List.foldl_append,hrun]
      dsimp only[List.foldl_cons,List.foldl_nil,StreetlightWalkStep,Prod.fst,Prod.snd]
      have hu:=unvisited_left_step w (l+1) r (by omega) (by omega)
      simp only[Int.add_sub_cancel] at hu
      rw[hu,abs_of_nonneg (sub_nonneg.mpr hm)]
      rfl
  | right l r e cost hl hs hr hp ih =>
    rcases ih with ⟨moves,hperm,htravel,hrun⟩
    have hb:=plan_interval p w s l (r-1) e cost hp
    have hep:l≤e ∧ e≤r-1:=by rcases hb.2.2 with h|h <;> omega
    have hm:=adjacent_monotone p e r (by omega) (by omega) hr hadj
    have hend:=congrArg (fun st : (Int × Int) × Int=>st.1.1) hrun
    dsimp only at hend
    rw[walk_endpoint] at hend
    refine ⟨moves++[(r,|Znth e p 0-Znth r p 0|)],?_,?_,?_⟩
    · simp only[Int.sub_add_cancel] at hperm
      rw[range_snoc (s+1) r (by omega),←List.append_assoc,List.map_append,List.map_cons,List.map_nil]
      exact hperm.append_right [r]
    · apply travel_append p moves _ s htravel
      rw[hend,travel_cons]
      refine ⟨le_refl _,?_⟩
      intro leg hleg;exact False.elim (List.not_mem_nil hleg)
    · rw[List.foldl_append,hrun]
      dsimp only[List.foldl_cons,List.foldl_nil,StreetlightWalkStep,Prod.fst,Prod.snd]
      have hu:=unvisited_right_step w l (r-1) (by omega) (by omega)
      simp only[Int.sub_add_cancel] at hu
      rw[hu,abs_of_nonpos (sub_nonpos.mpr hm)]
      unfold StreetlightUnvisitedPower
      simp only[Int.sub_add_cancel]
      congr 1
      ring

theorem general_dominated (p w : List Int) (s : Int) (moves : List (Int × Int))
    (hw:Zlength w=Zlength p) (hs:0≤s ∧ s<Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hweight:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (hperm:((SumLib.Zrange 0 s)++(SumLib.Zrange (s+1) (Zlength p))).Perm (moves.map Prod.fst))
    (htravel:StreetlightTravelAllowed p s moves) :
    ∃ e cost,StreetlightPlanFacts p w s 0 (Zlength p-1) e cost ∧ cost≤StreetlightTourEnergy w s moves := by
  have hv:∀ i∈moves.map Prod.fst,0≤i ∧ i<Zlength p:=by
    intro i hi
    rcases List.mem_append.mp (hperm.mem_iff.mpr hi) with hi|hi
    · have he:=(SumLib.In_Zrange 0 s i).mpr hi;omega
    · have he:=(SumLib.In_Zrange (s+1) (Zlength p) i).mpr hi;omega
  have hc:∀ i,0≤i ∧ i<Zlength p → i<s ∨ s<i → i∈moves.map Prod.fst:=by
    intro i hi ho
    apply hperm.mem_iff.mp
    apply List.mem_append.mpr
    rcases ho with ho|ho
    · exact Or.inl ((SumLib.In_Zrange 0 s i).mp ⟨hi.1,ho⟩)
    · exact Or.inr ((SumLib.In_Zrange (s+1) (Zlength p) i).mp ⟨by omega,hi.2⟩)
  have hremaining:((moves.map Prod.fst).map (fun i=>Znth i w 0)).sum=w.sum-Znth s w 0:=by
    rw[←(hperm.map (fun i=>Znth i w 0)).sum_eq,←hw,←unvisited_indices w s s (by omega) (by omega),unvisited_start w s (by omega)]
  have hn:=normalize_suffix p w s moves s 0 s s s 0 hw hadj hweight hv htravel hc
    (StreetlightPlanFacts.initial hs hw) ⟨le_refl _,le_refl _⟩ (by simp only[sub_self,abs_zero,zero_mul,add_zero,le_refl])
  rw[hremaining] at hn
  exact hn

theorem interval_minimum_global (p w : List Int) (s answer : Int)
    (hw:Zlength w=Zlength p) (hs:0≤s ∧ s<Zlength p)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hweight:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (hm:StreetlightMinimumEnergyFacts p w s answer) : StreetlightTourMinimumEnergy p w s answer := by
  rcases (min_identity _ answer).mp hm with ⟨⟨e,hp⟩,hmin⟩
  rcases canonical_realization p w s 0 (Zlength p-1) e answer hw hadj hp with ⟨moves,hperm,htravel,hrun⟩
  simp only[Int.sub_add_cancel] at hperm
  refine ⟨moves,⟨⟨hperm,htravel⟩,?_⟩,?_⟩
  · intro other ho
    rcases general_dominated p w s other hw hs hadj hweight ho.1 ho.2 with ⟨last,cost,hplan,hbound⟩
    have hlower:=hmin cost ⟨last,hplan⟩
    unfold StreetlightTourEnergy
    rw[hrun]
    exact le_trans hlower hbound
  · unfold StreetlightTourEnergy
    rw[hrun]

theorem inf_rows_zero (t : List (List Int)) (n : Int) (ht:StreetlightTableShape t n) : StreetlightInfRowsFacts t n 0 :=
  ⟨ht,fun row col hr hc=>by omega⟩

theorem inf_progress_start (t : List (List Int)) (n row : Int) (h:StreetlightInfRowsFacts t n row) :
    StreetlightInfProgressFacts t n row 0 := ⟨h,fun col hc=>by omega⟩

theorem inf_progress_close (t : List (List Int)) (n row : Int) (h:StreetlightInfProgressFacts t n row n) :
    StreetlightInfRowsFacts t n (row+1) := by
  refine ⟨h.1.1,?_⟩
  intro i j hi hj
  by_cases he:i=row
  · subst i;exact h.2 j hj
  · exact h.1.2 i j (by omega) hj

theorem inf_progress_update (t : List (List Int)) (n row col : Int) (d : List Int)
    (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n) (h:StreetlightInfProgressFacts t n row col) :
    StreetlightInfProgressFacts (replace_Znth row (replace_Znth col 2147483647 (Znth row t d)) t) n row (col+1) := by
  have hs:=h.1.1
  refine ⟨⟨shape_update t n row col 2147483647 d hs hr,?_⟩,?_⟩
  · intro i j hi hj
    rw[cell_update_other t n row col 2147483647 i j d hs hr hc (by omega) hj (Or.inl (by omega))]
    exact h.1.2 i j hi hj
  · intro j hj
    by_cases he:j=col
    · subst j;exact cell_update_same t n row col 2147483647 d hs hr hc
    · rw[cell_update_other t n row col 2147483647 row j d hs hr hc hr (by omega) (Or.inr he)]
      exact h.2 j (by omega)

theorem interval_update_left (p w : List Int) (lt rt : List (List Int)) (n s row col value i j : Int) (d : List Int)
    (h:StreetlightTableShape lt n) (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n)
    (hi:0≤i ∧ i<n) (hj:0≤j ∧ j<n) (hne:i≠row ∨ j≠col) :
    StreetlightIntervalCorrectFacts p w (replace_Znth row (replace_Znth col value (Znth row lt d)) lt) rt s i j ↔
    StreetlightIntervalCorrectFacts p w lt rt s i j := by
  unfold StreetlightIntervalCorrectFacts
  rw[cell_update_other lt n row col value i j d h hr hc hi hj hne]

theorem interval_update_right (p w : List Int) (lt rt : List (List Int)) (n s row col value i j : Int) (d : List Int)
    (h:StreetlightTableShape rt n) (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n)
    (hi:0≤i ∧ i<n) (hj:0≤j ∧ j<n) (hne:i≠row ∨ j≠col) :
    StreetlightIntervalCorrectFacts p w lt (replace_Znth row (replace_Znth col value (Znth row rt d)) rt) s i j ↔
    StreetlightIntervalCorrectFacts p w lt rt s i j := by
  unfold StreetlightIntervalCorrectFacts
  rw[cell_update_other rt n row col value i j d h hr hc hi hj hne]

theorem lengths_update_left (p w : List Int) (lt rt : List (List Int)) (n s len row col value : Int) (d : List Int)
    (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n) (he:col=row+len-1)
    (h:StreetlightLengthsDoneFacts p w lt rt n s len) :
    StreetlightLengthsDoneFacts p w (replace_Znth row (replace_Znth col value (Znth row lt d)) lt) rt n s len := by
  refine ⟨shape_update lt n row col value d h.1 hr,h.2.1,?_⟩
  intro k i j hk hij hi hj hs
  apply (interval_update_left p w lt rt n s row col value i j d h.1 hr hc (by omega) (by omega) (by omega)).mpr
  exact h.2.2 k i j hk hij hi hj hs

theorem lengths_update_right (p w : List Int) (lt rt : List (List Int)) (n s len row col value : Int) (d : List Int)
    (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n) (he:col=row+len-1)
    (h:StreetlightLengthsDoneFacts p w lt rt n s len) :
    StreetlightLengthsDoneFacts p w lt (replace_Znth row (replace_Znth col value (Znth row rt d)) rt) n s len := by
  refine ⟨h.1,shape_update rt n row col value d h.2.1 hr,?_⟩
  intro k i j hk hij hi hj hs
  apply (interval_update_right p w lt rt n s row col value i j d h.2.1 hr hc (by omega) (by omega) (by omega)).mpr
  exact h.2.2 k i j hk hij hi hj hs

theorem left_progress_start (p w : List Int) (lt rt : List (List Int)) (n s len first : Int)
    (hf:first=max 0 (s-len+1)) (h:StreetlightLengthsDoneFacts p w lt rt n s len) :
    StreetlightLeftProgressFacts p w lt rt n s len first := by
  refine ⟨h,?_⟩
  intro i j hi he hj hs
  omega

theorem left_progress_next_length (p w : List Int) (lt rt : List (List Int)) (n s len done : Int)
    (hd:done>min (n-len) s) (h:StreetlightLeftProgressFacts p w lt rt n s len done) :
    StreetlightLengthsDoneFacts p w lt rt n s (len+1) := by
  refine ⟨h.1.1,h.1.2.1,?_⟩
  intro k i j hk he hi hj hs
  by_cases hlt:k<len
  · exact h.1.2.2 k i j ⟨hk.1,hlt⟩ he hi hj hs
  · have heq:k=len:=by omega
    subst k
    exact h.2 i j (by omega) he hj hs

theorem ready_store_left (p w : List Int) (lt rt : List (List Int)) (n s len row col value : Int) (d : List Int)
    (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n) (he:col=row+len-1)
    (h:StreetlightLeftProgressFacts p w lt rt n s len row)
    (hv:StreetlightLeftEntryCorrectFacts p w s row col value) :
    StreetlightLeftEndpointReadyFacts p w (replace_Znth row (replace_Znth col value (Znth row lt d)) lt) rt n s len row := by
  refine ⟨⟨lengths_update_left p w lt rt n s len row col value d hr hc he h.1,?_⟩,?_⟩
  · intro i j hi hij hj hs
    apply (interval_update_left p w lt rt n s row col value i j d h.1.1 hr hc (by omega) (by omega) (Or.inl (by omega))).mpr
    exact h.2 i j hi hij hj hs
  · change StreetlightLeftEntryCorrectFacts p w s row (row+len-1)
      (Znth (row+len-1) (Znth row (replace_Znth row (replace_Znth col value (Znth row lt d)) lt) []) 0)
    rw[←he,cell_update_same lt n row col value d h.1.1 hr hc]
    exact hv

theorem progress_store_right (p w : List Int) (lt rt : List (List Int)) (n s len row col value : Int) (d : List Int)
    (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n) (he:col=row+len-1)
    (h:StreetlightLeftEndpointReadyFacts p w lt rt n s len row)
    (hv:StreetlightRightEntryCorrectFacts p w s row col value) :
    StreetlightLeftProgressFacts p w lt (replace_Znth row (replace_Znth col value (Znth row rt d)) rt) n s len (row+1) := by
  refine ⟨lengths_update_right p w lt rt n s len row col value d hr hc he h.1.1,?_⟩
  intro i j hi hij hj hs
  by_cases hei:i=row
  · subst i
    have hej:j=col:=by omega
    subst j
    refine ⟨?_,?_⟩
    · simpa only[←he] using h.2
    · rw[←he]
      change StreetlightRightEntryCorrectFacts p w s row col _
      rw[cell_update_same rt n row col value d h.1.1.2.1 hr hc]
      exact hv
  · apply (interval_update_right p w lt rt n s row col value i j d h.1.1.2.1 hr hc (by omega) (by omega) (Or.inl hei)).mpr
    exact h.1.2 i j (by omega) hij hj hs

theorem endpoint_cost_bounds (p w : List Int) (s l r e v : Int)
    (hp:∀ k,0≤k ∧ k<Zlength p → 0≤Znth k p 0 ∧ Znth k p 0≤8000)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hw:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (ht:w.sum≤5000) (h:StreetlightEndpointMinimumFacts p w s l r e v) :
    0≤v ∧ v≤(r-l)*40000000 :=
  plan_cost_bounds p w s l r e v hp hadj hw ht ((min_identity _ v).mp h).1

theorem left_entry_bounds (p w : List Int) (s l r v : Int)
    (hp:∀ k,0≤k ∧ k<Zlength p → 0≤Znth k p 0 ∧ Znth k p 0≤8000)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hw:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (ht:w.sum≤5000) (h:StreetlightLeftEntryCorrectFacts p w s l r v) :
    (0≤v ∧ v≤(r-l)*40000000) ∨ v=2147483647 := by
  rcases h with ⟨he,hr,hv⟩|⟨hl,hm⟩|⟨hl,hr,hv⟩
  · left;constructor <;> omega
  · exact Or.inl (endpoint_cost_bounds p w s l r l v hp hadj hw ht hm)
  · exact Or.inr hv

theorem right_entry_bounds (p w : List Int) (s l r v : Int)
    (hp:∀ k,0≤k ∧ k<Zlength p → 0≤Znth k p 0 ∧ Znth k p 0≤8000)
    (hadj:∀ k,0≤k ∧ k+1<Zlength p → Znth k p 0<Znth (k+1) p 0)
    (hw:∀ k,0≤k ∧ k<Zlength w → 1≤Znth k w 0 ∧ Znth k w 0≤100)
    (ht:w.sum≤5000) (h:StreetlightRightEntryCorrectFacts p w s l r v) :
    (0≤v ∧ v≤(r-l)*40000000) ∨ v=2147483647 := by
  rcases h with ⟨he,hr,hv⟩|⟨hr,hm⟩|⟨hl,hr,hv⟩
  · left;constructor <;> omega
  · exact Or.inl (endpoint_cost_bounds p w s l r r v hp hadj hw ht hm)
  · exact Or.inr hv

theorem complete_minimum (p w : List Int) (s a b : Int)
    (hw:Zlength w=Zlength p) (hs:0≤s ∧ s<Zlength p)
    (ha:StreetlightLeftEntryCorrectFacts p w s 0 (Zlength p-1) a)
    (hb:StreetlightRightEntryCorrectFacts p w s 0 (Zlength p-1) b)
    (hf:a<2147483647 ∨ b<2147483647) : StreetlightMinimumEnergyFacts p w s (min a b) := by
  apply (min_identity _ (min a b)).mpr
  have hm:min a b<2147483647:=by rcases hf with h|h <;> omega
  constructor
  · by_cases he:a≤b
    · rw[min_eq_left he]
      have hp:=((min_identity _ a).mp (left_entry_finite p w s 0 (Zlength p-1) a hs hw ha (by omega))).1
      exact ⟨0,hp⟩
    · rw[min_eq_right (by omega)]
      have hp:=((min_identity _ b).mp (right_entry_finite p w s 0 (Zlength p-1) b hs hw hb (by omega))).1
      exact ⟨Zlength p-1,hp⟩
  · rintro c ⟨e,hp⟩
    rcases (plan_interval p w s 0 (Zlength p-1) e c hp).2.2 with he|he
    · rw[he] at hp
      exact le_trans (min_le_left a b) (left_entry_lower p w s 0 (Zlength p-1) a c ha hp)
    · rw[he] at hp
      exact le_trans (min_le_right a b) (right_entry_lower p w s 0 (Zlength p-1) b c hb hp)

theorem diagonal_lengths (p w : List Int) (lt rt : List (List Int)) (n s : Int) (d : List Int)
    (hs:0≤s ∧ s<n) (hl:StreetlightTableShape lt n) (hr:StreetlightTableShape rt n) :
    StreetlightLengthsDoneFacts p w
      (replace_Znth s (replace_Znth s 0 (Znth s lt d)) lt)
      (replace_Znth s (replace_Znth s 0 (Znth s rt d)) rt) n s 2 := by
  refine ⟨shape_update lt n s s 0 d hl hs,shape_update rt n s s 0 d hr hs,?_⟩
  intro k i j hk he hi hj hsi
  have hk':k=1:=by omega
  have hi':i=s:=by omega
  have hj':j=s:=by omega
  subst i;subst j
  unfold StreetlightIntervalCorrectFacts
  rw[cell_update_same lt n s s 0 d hl hs hs,cell_update_same rt n s s 0 d hr hs hs]
  exact ⟨Or.inl ⟨rfl,rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl⟩⟩

end SimpleC.EE.LLM_bench.Algorithms.streetlight.streetlight_lib
