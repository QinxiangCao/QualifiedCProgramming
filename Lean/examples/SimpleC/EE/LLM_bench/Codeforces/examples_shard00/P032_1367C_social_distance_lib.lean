import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRect
import AUXLib.MonotonicList
import MaxMinLib.Interface
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib
open AUXLib MaxMinLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem count_as_sum (low high : Int) (P : Int  →  Prop) :
    SumLib.sum (fun i => (low≤i ∧ i<high) ∧ P i) (fun _ => 1) =
    SumLib.sum (fun i => low≤i ∧ i<high) (fun i => if P i then 1 else 0) := by
  classical
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange low high=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.foldr_cons,ih]
    · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]


noncomputable def Card (i : Int) (extra : Int → Prop) : Int := SumLib.sum (fun j:Int=>(0≤j ∧ j<i) ∧ extra j) (fun _=>1)
def Original (s : List Int) (i : Int) : Prop := (0≤i ∧ i<Zlength s) ∧ Znth i s 48=49
def Occupied (s : List Int) (extra : Int → Prop) (i : Int) : Prop := Original s i ∨ extra i
def RespectsDistance (k : Int) (occupied : Int → Prop) : Prop := ∀ i j,occupied i → occupied j → i≠j → Z.abs (i-j)>k
def AdditionalTables (s : List Int) (k : Int) (extra : Int → Prop) : Prop :=
  (∀ i,extra i → (0≤i ∧ i<Zlength s) ∧ Znth i s 48=48) ∧ RespectsDistance k (Occupied s extra)
def Pre (k : Int) (s : List Int) : Prop := (1≤k ∧ k≤Zlength s) ∧ Zlength s≤200000 ∧ Forall (fun c=>c=48 ∨ c=49) s ∧ RespectsDistance k (Original s)
noncomputable def Spec (k : Int) (s : List Int) (out : Int) : Prop :=
  max_value_of_subset (·≤·) (fun candidate:(Int → Prop)×Int=>AdditionalTables s k candidate.1 ∧ candidate.2=Card (Zlength s) candidate.1) Prod.snd out
def RightNearest (s : List Int) (k start nearest : Int) : Prop :=
  (0≤start ∧ start≤Zlength s) ∧ ((nearest=Zlength s+k ∧ ∀ j,start≤j ∧ j<Zlength s → Znth j s 48≠49) ∨
    ((start≤nearest ∧ nearest<Zlength s) ∧ Znth nearest s 48=49 ∧ ∀ j,start≤j ∧ j<nearest → Znth j s 48≠49))
def RightNearestSuffix (s : List Int) (k start : Int) (values : List Int) : Prop :=
  Zlength values=Zlength s-start ∧ ∀ off,0≤off ∧ off<Zlength values → RightNearest s k (start+off) (Znth off values 0)
def LastOccupiedBefore (s : List Int) (k : Int) (extra : Int → Prop) (processed last : Int) : Prop :=
  (last= -k-1 ∧ ∀ j,0≤j ∧ j<processed → ¬Occupied s extra j) ∨
  ((0≤last ∧ last<processed) ∧ Occupied s extra last ∧ ∀ j,last<j ∧ j<processed → ¬Occupied s extra j)
noncomputable def PrefixPlacementState (s : List Int) (k processed last answer : Int) : Prop :=
  (0≤processed ∧ processed≤Zlength s) ∧ ∃ extra,AdditionalTables s k extra ∧ (∀ j,extra j → j<processed) ∧
  answer=Card processed extra ∧ LastOccupiedBefore s k extra processed last ∧
  (∀ competitor,AdditionalTables s k competitor → Card processed competitor≤answer) ∧
  ∀ competitor,AdditionalTables s k competitor → Card processed competitor=answer → ∃ cl,LastOccupiedBefore s k competitor processed cl ∧ last≤cl

theorem card_sum (i : Int) (p : Int → Prop) : Card i p=SumLib.sum (fun j:Int=>0≤j ∧ j<i) (fun j=>if p j then 1 else 0) := by
  unfold Card
  exact count_as_sum 0 i p
theorem card_zero (p : Int → Prop) : Card 0 p=0 := by
  rw[card_sum,SumLib.sum_Z_range_empty 0 0 _ (by omega)]
theorem card_ext (i : Int) (p q : Int → Prop) (h:∀ j,0≤j ∧ j<i → (p j↔q j)) : Card i p=Card i q := by
  rw[card_sum,card_sum]
  apply SumLib.sum_Z_range_ext
  intro j hj
  rw[h j hj]
theorem card_step (i : Int) (p : Int → Prop) (hi:0≤i) : Card (i+1) p=Card i p+if p i then 1 else 0 := by
  rw[card_sum,card_sum,SumLib.sum_Z_range_extend_right 0 i _ hi]

theorem nearest_bounds (s : List Int) (k i r : Int) (hk:0≤k) (h:RightNearest s k i r) : i≤r ∧ r≤Zlength s+k := by
  rcases h with ⟨hi,⟨he,_⟩|⟨hr,_,_⟩⟩ <;> omega
theorem nearest_empty (s : List Int) (k : Int) : RightNearest s k (Zlength s) (Zlength s+k) := by
  exact ⟨⟨Zlength_nonneg s,le_refl _⟩,Or.inl ⟨rfl,fun j hj=>by omega⟩⟩
theorem suffix_empty (s : List Int) (k : Int) : RightNearestSuffix s k (Zlength s) [] := by
  exact ⟨by rw[Zlength_nil];omega,fun off ho=>by rw[Zlength_nil] at ho;omega⟩
theorem nearest_hit (s : List Int) (k i : Int) (hi:0≤i ∧ i<Zlength s) (he:Znth i s 48=49) : RightNearest s k i i :=
  ⟨by omega,Or.inr ⟨by omega,he,fun j hj=>by omega⟩⟩
theorem nearest_miss (s : List Int) (k i r : Int) (hi:0≤i ∧ i<Zlength s) (he:Znth i s 48≠49) (h:RightNearest s k (i+1) r) : RightNearest s k i r := by
  refine ⟨by omega,?_⟩
  rcases h.2 with ⟨hr,hn⟩|⟨hr,hv,hn⟩
  · left;refine ⟨hr,?_⟩;intro j hj
    by_cases hji:j=i
    · simpa only[hji] using he
    · exact hn j (by omega)
  · right;refine ⟨by omega,hv,?_⟩;intro j hj
    by_cases hji:j=i
    · simpa only[hji] using he
    · exact hn j (by omega)
theorem suffix_cons (s values : List Int) (k i r : Int) (h:RightNearestSuffix s k (i+1) values) (hr:RightNearest s k i r) : RightNearestSuffix s k i (r::values) := by
  refine ⟨?_,?_⟩
  · rw[Zlength_cons,h.1];omega
  · intro off ho
    rw[Zlength_cons] at ho
    by_cases he:off=0
    · subst off;simpa only[Int.add_zero,Znth0_cons] using hr
    · rw[Znth_cons 0 off r values (by omega)]
      have hp:=h.2 (off-1) (by omega)
      rw[show i+1+(off-1)=i+off by omega] at hp
      exact hp

theorem last_left (s : List Int) (k i last j : Int) (e : Int → Prop) (h:LastOccupiedBefore s k e i last) (hj:0≤j ∧ j<i) (ho:Occupied s e j) : j≤last := by
  rcases h with ⟨_,hn⟩|⟨hl,_,hn⟩
  · exact False.elim (hn j hj ho)
  · by_contra hc;exact hn j (by omega) ho
theorem last_bounds (s : List Int) (k i last : Int) (e : Int → Prop) (hk:0≤k) (hi:0≤i) (h:LastOccupiedBefore s k e i last) : -k-1≤last ∧ last<i := by
  rcases h with ⟨he,_⟩|⟨hl,_,_⟩ <;> omega
theorem last_extend (s : List Int) (k i last : Int) (e : Int → Prop) (h:LastOccupiedBefore s k e i last) (hn:¬Occupied s e i) : LastOccupiedBefore s k e (i+1) last := by
  rcases h with ⟨he,hno⟩|⟨hl,ho,hno⟩
  · left;refine ⟨he,?_⟩;intro j hj
    by_cases he:j=i
    · simpa only[he] using hn
    · exact hno j (by omega)
  · right;refine ⟨by omega,ho,?_⟩;intro j hj
    by_cases he:j=i
    · simpa only[he] using hn
    · exact hno j (by omega)
theorem last_at (s : List Int) (k i : Int) (e : Int → Prop) (hi:0≤i) (ho:Occupied s e i) : LastOccupiedBefore s k e (i+1) i :=
  Or.inr ⟨by omega,ho,fun j hj=>by omega⟩
theorem extra_not_original (s : List Int) (k i : Int) (e : Int → Prop) (h:AdditionalTables s k e) (ho:Znth i s 48=49) : ¬e i := by
  intro he;have ht:=h.1 i he;omega

theorem initial (s : List Int) (k : Int) (h:Pre k s) : PrefixPlacementState s k 0 (-k-1) 0 := by
  refine ⟨by have hl:=Zlength_nonneg s;omega,(fun _=>False),?_,?_,?_,?_,?_,?_⟩
  · refine ⟨fun j hj=>False.elim hj,?_⟩
    intro x y hx hy hne
    exact h.2.2.2 x y (hx.resolve_right id) (hy.resolve_right id) hne
  · intro j hj;exact False.elim hj
  · exact (card_zero _).symm
  · exact Or.inl ⟨rfl,fun j hj=>by omega⟩
  · intro e he;rw[card_zero]
  · intro e he hc;exact ⟨-k-1,Or.inl ⟨rfl,fun j hj=>by omega⟩,le_refl _⟩

theorem close_original (s : List Int) (k i r : Int) (hi:0≤i ∧ i<Zlength s) (he:Znth i s 48≠49) (hr:RightNearest s k i r) (hg:r-i≤k) :
    ∃ q,(i<q ∧ q≤i+k) ∧ Original s q := by
  rcases hr.2 with ⟨heq,_⟩|⟨hb,ho,hn⟩
  · omega
  · have hne:i≠r := by intro h;subst r;exact he ho
    exact ⟨r,by omega,by omega,ho⟩
theorem zabs_eq (x : Int) : Z.abs x=abs x := by
  change (x.natAbs:Int)=abs x
  exact Int.natCast_natAbs x

theorem close_forbids (s : List Int) (k i q : Int) (e : Int → Prop) (he:AdditionalTables s k e) (hq:Original s q) (hd:i<q ∧ q≤i+k) : ¬e i := by
  intro hei
  have hh:=he.2 i q (Or.inr hei) (Or.inl hq) (by omega)
  rw[zabs_eq] at hh
  rw[abs_of_nonpos (by omega)] at hh
  omega

theorem add (s values : List Int) (k i last answer : Int) (hp:Pre k s) (hi:0≤i ∧ i<Zlength s) (hempty:Znth i s 48=48)
    (hs:PrefixPlacementState s k i last answer) (hl:i-last>k) (hr:RightNearestSuffix s k 0 values) (hg:Znth i values 0-i>k) :
    PrefixPlacementState s k (i+1) i (answer+1) := by
  rcases hs.2 with ⟨e,he,esup,hcard,elast,eopt,edom⟩
  let ee:=fun j=>e j ∨ j=i
  have eo:¬e i := fun h=>by have hh:=esup i h;omega
  have noorig:¬Original s i := by intro h;have hh:=h.2;omega
  have near:=hr.2 i (by rw[hr.1];omega)
  simp only[Int.zero_add] at near
  have far:∀ j,Occupied s e j → j≠i → abs (i-j)>k := by
    intro j hj hne
    by_cases hjl:j<i
    · have hj0:0≤j := by rcases hj with ho|hx;exact ho.1.1;exact (he.1 j hx).1.1
      have hjlast:=last_left s k i last j e elast ⟨hj0,hjl⟩ hj
      rw[abs_of_nonneg (by omega)];omega
    · have hij:i<j := by omega
      have horig:Original s j := by
        rcases hj with ho|hx
        · exact ho
        · have hh:=esup j hx;omega
      have hle:Znth i values 0≤j := by
        rcases near.2 with ⟨heq,hn⟩|⟨hb,hv,hn⟩
        · exact False.elim (hn j ⟨by omega,horig.1.2⟩ horig.2)
        · by_contra hc;exact hn j ⟨by omega,by omega⟩ horig.2
      rw[abs_of_nonpos (by omega)];omega
  have hee:AdditionalTables s k ee := by
    refine ⟨?_,?_⟩
    · intro j hj;rcases hj with hx|rfl;exact he.1 j hx;exact ⟨hi,hempty⟩
    · intro x y hx hy hne
      have hx':Occupied s e x ∨ x=i := by
        rcases hx with ho|hx
        · exact Or.inl (Or.inl ho)
        · rcases hx with ho|hi
          · exact Or.inl (Or.inr ho)
          · exact Or.inr hi
      have hy':Occupied s e y ∨ y=i := by
        rcases hy with ho|hy
        · exact Or.inl (Or.inl ho)
        · rcases hy with ho|hi
          · exact Or.inl (Or.inr ho)
          · exact Or.inr hi
      rcases hx' with hxo|hxi <;> rcases hy' with hyo|hyi
      · exact he.2 x y hxo hyo hne
      · rw[hyi,zabs_eq,abs_sub_comm]
        exact far x hxo (by omega)
      · rw[hxi,zabs_eq]
        exact far y hyo (by omega)
      · exact False.elim (hne (hxi.trans hyi.symm))
  have hc:Card i ee=Card i e := by
    apply card_ext;intro j hj;change (e j ∨ j=i)↔e j;constructor
    · rintro (he|he);exact he;omega
    · exact Or.inl
  refine ⟨by omega,ee,hee,?_,?_,last_at s k i ee hi.1 (Or.inr (Or.inr rfl)),?_,?_⟩
  · intro j hj;rcases hj with hj|rfl;have hh:=esup j hj;omega;omega
  · rw[card_step _ _ hi.1,if_pos (show ee i from Or.inr rfl),hc,←hcard]
  · intro c hc
    have ho:=eopt c hc
    rw[card_step _ _ hi.1]
    by_cases hh:c i <;> simp only[hh,↓reduceIte] <;> omega
  · intro c hc hcount
    have ho:=eopt c hc
    have hci:c i := by
      by_contra hh;rw[card_step _ _ hi.1,if_neg hh] at hcount;omega
    exact ⟨i,last_at s k i c hi.1 (Or.inr hci),le_refl _⟩

theorem equal_left_forbids (s : List Int) (k i last answer : Int) (hp:Pre k s) (hi:0≤i)
    (hs:PrefixPlacementState s k i last answer) (hg:i-last≤k) (c:Int → Prop) (hc:AdditionalTables s k c) (hcount:Card i c=answer) : ¬c i := by
  rcases hs.2 with ⟨e,he,esup,ec,el,eo,ed⟩
  rcases ed c hc hcount with ⟨cl,hl,hle⟩
  intro hci
  rcases hl with ⟨heq,_⟩|⟨hb,ho,_⟩
  · have hk:=hp.1;omega
  · have hd:=hc.2 i cl (Or.inr hci) ho (by omega)
    rw[zabs_eq] at hd
    rw[abs_of_nonneg (by omega)] at hd;omega

theorem skip (s : List Int) (k i last answer : Int) (hp:Pre k s) (hi:0≤i ∧ i<Zlength s) (hempty:Znth i s 48=48)
    (hs:PrefixPlacementState s k i last answer)
    (forbid:∀ c,AdditionalTables s k c → Card i c=answer → ¬c i) : PrefixPlacementState s k (i+1) last answer := by
  rcases hs.2 with ⟨e,he,esup,ec,el,eo,ed⟩
  have eni:¬e i := fun h=>by have hh:=esup i h;omega
  have eno:¬Occupied s e i := by rintro (ho|he);have hh:=ho.2;omega;exact eni he
  have hlast:=last_bounds s k i last e (by have hk:=hp.1;omega) hi.1 el
  refine ⟨by omega,e,he,?_,?_,last_extend s k i last e el eno,?_,?_⟩
  · intro j hj;have hh:=esup j hj;omega
  · rw[card_step _ _ hi.1,if_neg eni,Int.add_zero];exact ec
  · intro c hc
    have ho:=eo c hc
    rw[card_step _ _ hi.1]
    by_cases hh:c i
    · rw[if_pos hh];have hne:Card i c≠answer := fun h=>forbid c hc h hh;omega
    · rw[if_neg hh];omega
  · intro c hc hcount
    by_cases hh:c i
    · exact ⟨i,last_at s k i c hi.1 (Or.inr hh),by omega⟩
    · rw[card_step _ _ hi.1,if_neg hh,Int.add_zero] at hcount
      rcases ed c hc hcount with ⟨cl,hcl,hle⟩
      have hno:¬Occupied s c i := by rintro (ho|he);have ht:=ho.2;omega;exact hh he
      exact ⟨cl,last_extend s k i cl c hcl hno,hle⟩
theorem skip_left (s : List Int) (k i last answer : Int) (hp:Pre k s) (hi:0≤i ∧ i<Zlength s) (hempty:Znth i s 48=48)
    (hs:PrefixPlacementState s k i last answer) (hg:i-last≤k) : PrefixPlacementState s k (i+1) last answer :=
  skip s k i last answer hp hi hempty hs (equal_left_forbids s k i last answer hp hi.1 hs hg)
theorem skip_right (s values : List Int) (k i last answer : Int) (hp:Pre k s) (hi:0≤i ∧ i<Zlength s) (hempty:Znth i s 48=48)
    (hs:PrefixPlacementState s k i last answer) (hr:RightNearestSuffix s k 0 values) (hg:Znth i values 0-i≤k) : PrefixPlacementState s k (i+1) last answer := by
  have hn:=hr.2 i (by rw[hr.1];omega)
  simp only[Int.zero_add] at hn
  rcases close_original s k i _ hi (by omega) hn hg with ⟨q,hq,ho⟩
  exact skip s k i last answer hp hi hempty hs (fun c hc _=>close_forbids s k i q c hc ho hq)
theorem occupied_step (s : List Int) (k i last answer : Int) (hi:0≤i ∧ i<Zlength s) (hocc:Znth i s 48=49)
    (hs:PrefixPlacementState s k i last answer) : PrefixPlacementState s k (i+1) i answer := by
  rcases hs.2 with ⟨e,he,esup,ec,el,eo,ed⟩
  refine ⟨by omega,e,he,?_,?_,last_at s k i e hi.1 (Or.inl ⟨hi,hocc⟩),?_,?_⟩
  · intro j hj;have hh:=esup j hj;omega
  · rw[card_step _ _ hi.1,if_neg (extra_not_original s k i e he hocc),Int.add_zero];exact ec
  · intro c hc;rw[card_step _ _ hi.1,if_neg (extra_not_original s k i c hc hocc),Int.add_zero];exact eo c hc
  · intro c hc hcount;exact ⟨i,last_at s k i c hi.1 (Or.inl ⟨hi,hocc⟩),le_refl _⟩
theorem complete (s : List Int) (k last answer : Int) (h:PrefixPlacementState s k (Zlength s) last answer) : Spec k s answer := by
  rcases h.2 with ⟨e,he,esup,ec,el,eo,ed⟩
  refine ⟨(e,answer),⟨⟨he,ec⟩,?_⟩,rfl⟩
  intro c hc
  have hh:=eo c.1 hc.1
  change c.2≤answer
  rw[hc.2];exact hh
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib
