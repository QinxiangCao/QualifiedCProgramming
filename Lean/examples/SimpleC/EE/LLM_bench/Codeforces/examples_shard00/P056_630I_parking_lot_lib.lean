import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib
open AUXLib

def BeautifulParking (n:Int) (cars:List Int):Prop:=
  Zlength cars=2*n-2 ∧ Forall (fun c=>1≤c ∧ c≤4) cars ∧
  ∃i make,0≤i ∧ i+n≤Zlength cars ∧ (∀j,i≤j ∧ j<i+n → Znth j cars 0=make) ∧
    (i=0 ∨ Znth (i-1) cars 0≠make) ∧ (i+n=Zlength cars ∨ Znth (i+n) cars 0≠make)
def Pre (n:Int):Prop:=3≤n ∧ n≤30
def colors:Finset Int:={1,2,3,4}
def fillings:Nat→Finset (List Int)
  | 0=>{[]}
  | n+1=>(colors ×ˢ fillings n).image (fun p=>p.1::p.2)
noncomputable def validCars (n:Int):Finset (List Int):=by
  classical
  exact (fillings (2*n-2).toNat).filter (BeautifulParking n)
noncomputable def Spec (n out:Int):Prop:=out=(validCars n).card

theorem colors_mem (c:Int):c∈colors ↔ 1≤c ∧ c≤4 := by
  simp only[colors,Finset.mem_insert,Finset.mem_singleton]
  omega
theorem colors_card:colors.card=4 := by decide
theorem fillings_mem (n:Nat) (xs:List Int):xs∈fillings n ↔ xs.length=n ∧ ∀x∈xs,1≤x ∧ x≤4 := by
  induction n generalizing xs with
  | zero => simp only[fillings,Finset.mem_singleton,List.length_eq_zero_iff];constructor
            · intro he;subst xs;exact ⟨rfl,by intro x hx;cases hx⟩
            · exact And.left
  | succ n ih =>
    simp only[fillings,Finset.mem_image,Finset.mem_product]
    constructor
    · rintro ⟨⟨c,ys⟩,⟨hc,hy⟩,rfl⟩
      obtain ⟨hl,hys⟩:=(ih ys).mp hy
      refine ⟨by simp only[List.length_cons,hl],?_⟩
      intro x hx;rcases List.mem_cons.mp hx with rfl|hx
      · exact (colors_mem x).mp hc
      · exact hys x hx
    · rintro ⟨hl,hxs⟩
      cases xs with
      | nil => simp only[List.length_nil] at hl;omega
      | cons c ys =>
        refine ⟨(c,ys),⟨(colors_mem c).mpr (hxs c (List.mem_cons_self)),?_⟩,rfl⟩
        apply (ih ys).mpr
        exact ⟨by simp only[List.length_cons] at hl;omega,fun x hx=>hxs x (List.mem_cons_of_mem c hx)⟩
theorem fillings_card (n:Nat):(fillings n).card=4^n := by
  induction n with
  | zero => simp only[fillings,Finset.card_singleton,pow_zero]
  | succ n ih =>
    rw[fillings,Finset.card_image_of_injective]
    · rw[Finset.card_product,colors_card,ih,pow_succ];omega
    · rintro ⟨a,xs⟩ ⟨b,ys⟩ hh
      have he:=List.cons.inj hh
      exact Prod.ext he.1 he.2

theorem validCars_mem (n:Int) (xs:List Int) (hn:1≤n):xs∈validCars n ↔ BeautifulParking n xs := by
  classical
  rw[validCars,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨(fillings_mem _ xs).mpr ⟨?_,?_⟩,h⟩
    · have hl:=h.1;change (xs.length:Int)=2*n-2 at hl;omega
    · intro x hx;exact Forall.iff_forall_mem.mp h.2.1 x hx

def ParkingBlock (n:Int) (cars:List Int) (i make:Int):Prop:=
  0≤i ∧ i+n≤Zlength cars ∧ (∀j,i≤j ∧ j<i+n → Znth j cars 0=make) ∧
    (i=0 ∨ Znth (i-1) cars 0≠make) ∧ (i+n=Zlength cars ∨ Znth (i+n) cars 0≠make)

theorem block_unique (n:Int) (cars:List Int) (i make k other:Int)
    (hn:3≤n) (hl:Zlength cars=2*n-2)
    (hi:ParkingBlock n cars i make) (hk:ParkingBlock n cars k other):i=k ∧ make=other := by
  obtain ⟨hi0,hiend,hib,hil,hir⟩:=hi
  obtain ⟨hk0,hkend,hkb,hkl,hkr⟩:=hk
  have he:i=k:=by
    rcases lt_trichotomy i k with hlt|he|hgt
    · have hm:make=other:=(hib k (by omega)).symm.trans (hkb k (by omega))
      rcases hkl with hz|hne
      · omega
      · exact False.elim (hne ((hib (k-1) (by omega)).trans hm))
    · exact he
    · have hm:make=other:=(hib i (by omega)).symm.trans (hkb i (by omega))
      rcases hil with hz|hne
      · omega
      · exact False.elim (hne ((hkb (i-1) (by omega)).trans hm.symm))
  refine ⟨he,?_⟩
  exact (hib i (by omega)).symm.trans (hkb i (by omega))

def boundaryPairs:Finset (Int×Int):=(colors ×ˢ colors).filter (fun p=>p.1≠p.2)
def boundaryTriples:Finset (Int×Int×Int):=(colors ×ˢ (colors ×ˢ colors)).filter (fun p=>p.1≠p.2.1 ∧ p.1≠p.2.2)
theorem boundaryPairs_card:boundaryPairs.card=12 := by decide
theorem boundaryTriples_card:boundaryTriples.card=36 := by decide
theorem boundaryPairs_mem (a b:Int):(a,b)∈boundaryPairs ↔ (1≤a ∧ a≤4) ∧ (1≤b ∧ b≤4) ∧ a≠b := by
  simp only[boundaryPairs,Finset.mem_filter,Finset.mem_product,colors_mem,Prod.fst,Prod.snd]
  exact and_assoc
theorem boundaryTriples_mem (a b c:Int):(a,b,c)∈boundaryTriples ↔
    (1≤a ∧ a≤4) ∧ (1≤b ∧ b≤4) ∧ (1≤c ∧ c≤4) ∧ a≠b ∧ a≠c := by
  simp only[boundaryTriples,Finset.mem_filter,Finset.mem_product,colors_mem,Prod.fst,Prod.snd]
  tauto

def edgeReps (n:Nat):Finset (Bool×(Int×Int)×List Int):=
  Finset.univ ×ˢ (boundaryPairs ×ˢ fillings (n-3))
def interiorReps (n:Nat):Finset (Nat×(Int×Int×Int)×List Int):=
  Finset.range (n-3) ×ˢ (boundaryTriples ×ˢ fillings (n-4))
def edgeCars (n:Nat) (r:Bool×(Int×Int)×List Int):List Int:=
  if r.1 then List.replicate n r.2.1.1++[r.2.1.2]++r.2.2
  else r.2.2++[r.2.1.2]++List.replicate n r.2.1.1
def interiorCars (n:Nat) (r:Nat×(Int×Int×Int)×List Int):List Int:=
  r.2.2.take r.1++[r.2.1.2.1]++List.replicate n r.2.1.1++[r.2.1.2.2]++r.2.2.drop r.1
theorem edgeReps_card (n:Nat):(edgeReps n).card=24*4^(n-3) := by
  rw[edgeReps,Finset.card_product,Finset.card_product,boundaryPairs_card,fillings_card]
  change 2*(12*4^(n-3))=24*4^(n-3)
  omega
theorem interiorReps_card (n:Nat):(interiorReps n).card=(n-3)*36*4^(n-4) := by
  rw[interiorReps,Finset.card_product,Finset.card_product,Finset.card_range,boundaryTriples_card,fillings_card]
  ring

theorem replicate_length (n:Nat) (v:Int):Zlength (List.replicate n v)=n := by
  change ((List.replicate n v).length:Int)=n
  rw[List.length_replicate]

theorem run_block (n:Nat) (make:Int) (left right:List Int) (hn:0<n)
    (hl:left=[] ∨ Znth (Zlength left-1) left 0≠make)
    (hr:right=[] ∨ Znth 0 right 0≠make):
    ParkingBlock n (left++(List.replicate n make++right)) (Zlength left) make := by
  have hll:=Zlength_nonneg left
  have hrl:=Zlength_nonneg right
  have hrep:=replicate_length n make
  have hlen:Zlength (left++(List.replicate n make++right))=Zlength left+n+Zlength right:=by
    rw[Zlength_app,Zlength_app,hrep];omega
  refine ⟨hll,by rw[hlen];omega,?_,?_,?_⟩
  · intro j hj
    rw[app_Znth2 0 left (List.replicate n make++right) j (by omega)]
    have hb:0≤j-Zlength left ∧ j-Zlength left<Zlength (List.replicate n make):=by rw[hrep];omega
    have he:=ListLib.app_Znth1 0 (List.replicate n make) right (j-Zlength left) hb
    change Znth (j-Zlength left) (List.replicate n make++right) 0=Znth (j-Zlength left) (List.replicate n make) 0 at he
    rw[he];exact Znth_repeat_lt 0 n (j-Zlength left) make (by change 0≤j-Zlength left ∧ j-Zlength left<(n:Int);omega)
  · rcases hl with hl|hl
    · left;rw[hl,Zlength_nil]
    · by_cases hz:Zlength left=0
      · exact Or.inl hz
      · right
        have hb:0≤Zlength left-1 ∧ Zlength left-1<Zlength left:=by omega
        have he:=ListLib.app_Znth1 0 left (List.replicate n make++right) (Zlength left-1) hb
        change Znth (Zlength left-1) (left++(List.replicate n make++right)) 0=Znth (Zlength left-1) left 0 at he
        rw[he];exact hl
  · rcases hr with hr|hr
    · left;rw[hlen,hr,Zlength_nil];omega
    · right
      rw[app_Znth2 0 left (List.replicate n make++right) (Zlength left+n) (by omega)]
      rw[show Zlength left+(n:Int)-Zlength left=n by omega]
      rw[app_Znth2 0 (List.replicate n make) right n (by omega),hrep,Int.sub_self]
      exact hr

theorem append_parts_equal (left right left' right':List Int)
    (hl:left.length=left'.length) (he:left++right=left'++right'):left=left' ∧ right=right' := by
  induction left generalizing left' with
  | nil =>
    have hz:left'=[]:=by apply List.length_eq_zero_iff.mp;simpa only[List.length_nil] using hl.symm
    subst left';exact ⟨rfl,he⟩
  | cons a left ih =>
    cases left' with
    | nil => simp only[List.length_cons,List.length_nil] at hl;omega
    | cons b left' =>
      have hp:=List.cons.inj he
      have hs:=ih left' (by simp only[List.length_cons] at hl;omega) hp.2
      exact ⟨by rw[hp.1,hs.1],hs.2⟩

theorem edge_block (n:Nat) (r:Bool×(Int×Int)×List Int) (hn:3≤n) (hr:r∈edgeReps n):
    ParkingBlock n (edgeCars n r) (if r.1 then 0 else (n:Int)-2) r.2.1.1 := by
  obtain ⟨side,⟨make,neighbor⟩,free⟩:=r
  have hr':(make,neighbor)∈boundaryPairs ∧ free∈fillings (n-3):=by
    simpa only[edgeReps,Finset.mem_product,Finset.mem_univ,true_and] using hr
  obtain ⟨hp,hf⟩:=hr'
  obtain ⟨hm,hb,hne⟩:=(boundaryPairs_mem make neighbor).mp hp
  have hfl:Zlength free=(n:Int)-3:=by
    have hh:=((fillings_mem (n-3) free).mp hf).1
    change (free.length:Int)=(n:Int)-3;omega
  cases side with
  | false =>
    have hleft:Zlength (free++[neighbor])=(n:Int)-2:=by rw[Zlength_app,Zlength_cons,Zlength_nil,hfl];omega
    have hlast:Znth (Zlength (free++[neighbor])-1) (free++[neighbor]) 0=neighbor:=by
      rw[app_Znth2 0 free [neighbor] _ (by rw[hleft,hfl];omega)]
      rw[hleft,hfl,show (n:Int)-2-1-((n:Int)-3)=0 by omega]
      rfl
    have hh:=run_block n make (free++[neighbor]) [] (by omega) (Or.inr (by rw[hlast];exact Ne.symm hne)) (Or.inl rfl)
    simpa only[edgeCars,Bool.false_eq_true,if_false,List.append_nil,hleft] using hh
  | true =>
    have hh:=run_block n make [] (neighbor::free) (by omega) (Or.inl rfl) (Or.inr (by change neighbor≠make;exact Ne.symm hne))
    simpa only[edgeCars,if_true,Zlength_nil,List.nil_append,List.append_assoc,List.singleton_append] using hh

theorem edge_valid (n:Nat) (r:Bool×(Int×Int)×List Int) (hn:3≤n) (hr:r∈edgeReps n):
    BeautifulParking n (edgeCars n r) := by
  obtain ⟨side,⟨make,neighbor⟩,free⟩:=r
  have hr':(make,neighbor)∈boundaryPairs ∧ free∈fillings (n-3):=by
    simpa only[edgeReps,Finset.mem_product,Finset.mem_univ,true_and] using hr
  obtain ⟨hp,hf⟩:=hr'
  obtain ⟨hm,hb,hne⟩:=(boundaryPairs_mem make neighbor).mp hp
  obtain ⟨hfl,hfc⟩:=(fillings_mem (n-3) free).mp hf
  refine ⟨?_,?_,_,_,edge_block n _ hn hr⟩
  · change ((edgeCars n (side,(make,neighbor),free)).length:Int)=2*(n:Int)-2
    cases side <;> simp only[edgeCars,if_true,Bool.false_eq_true,if_false,List.length_append,List.length_replicate,List.length_cons,List.length_nil,hfl] <;>omega
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    cases side <;> simp only[edgeCars,if_true,Bool.false_eq_true,if_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at hx
    · rcases hx with (hx|he)|⟨_,he⟩
      · exact hfc x hx
      · simpa only[he] using hb
      · simpa only[he] using hm
    · rcases hx with (⟨_,he⟩|he)|hx
      · simpa only[he] using hm
      · simpa only[he] using hb
      · exact hfc x hx

theorem interior_block (n:Nat) (r:Nat×(Int×Int×Int)×List Int) (hn:3≤n) (hr:r∈interiorReps n):
    ParkingBlock n (interiorCars n r) ((r.1:Int)+1) r.2.1.1 := by
  obtain ⟨i,⟨make,b,c⟩,free⟩:=r
  have hr':i<n-3 ∧ (make,b,c)∈boundaryTriples ∧ free∈fillings (n-4):=by
    simpa only[interiorReps,Finset.mem_product,Finset.mem_range] using hr
  obtain ⟨hi,hp,hf⟩:=hr'
  obtain ⟨hm,hb,hc,hmb,hmc⟩:=(boundaryTriples_mem make b c).mp hp
  have hfl:=((fillings_mem (n-4) free).mp hf).1
  have hil:i≤free.length:=by omega
  have htl:Zlength (free.take i)=i:=by
    change ((free.take i).length:Int)=i
    rw[List.length_take,Nat.min_eq_left hil]
  have hleft:Zlength (free.take i++[b])=(i:Int)+1:=by
    rw[Zlength_app,Zlength_cons,Zlength_nil,htl];omega
  have hlast:Znth (Zlength (free.take i++[b])-1) (free.take i++[b]) 0=b:=by
    rw[app_Znth2 0 (free.take i) [b] _ (by rw[hleft,htl];omega),hleft,htl]
    rw[show (i:Int)+1-1-(i:Int)=0 by omega]
    rfl
  have hh:=run_block n make (free.take i++[b]) (c::free.drop i) (by omega)
    (Or.inr (by rw[hlast];exact Ne.symm hmb)) (Or.inr (by change c≠make;exact Ne.symm hmc))
  simpa only[interiorCars,List.append_assoc,List.singleton_append,hleft] using hh

theorem interior_valid (n:Nat) (r:Nat×(Int×Int×Int)×List Int) (hn:3≤n) (hr:r∈interiorReps n):
    BeautifulParking n (interiorCars n r) := by
  obtain ⟨i,⟨make,b,c⟩,free⟩:=r
  have hr':i<n-3 ∧ (make,b,c)∈boundaryTriples ∧ free∈fillings (n-4):=by
    simpa only[interiorReps,Finset.mem_product,Finset.mem_range] using hr
  obtain ⟨hi,hp,hf⟩:=hr'
  obtain ⟨hm,hb,hc,hmb,hmc⟩:=(boundaryTriples_mem make b c).mp hp
  obtain ⟨hfl,hfc⟩:=(fillings_mem (n-4) free).mp hf
  have hil:i≤free.length:=by omega
  refine ⟨?_,?_,_,_,interior_block n _ hn hr⟩
  · change ((interiorCars n (i,(make,b,c),free)).length:Int)=2*(n:Int)-2
    simp only[interiorCars,List.length_append,List.length_take,List.length_drop,List.length_replicate,List.length_cons,List.length_nil,Nat.min_eq_left hil]
    omega
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    simp only[interiorCars,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at hx
    rcases hx with (((hx|he)|⟨_,he⟩)|he)|hx
    · exact hfc x (List.mem_of_mem_take hx)
    · simpa only[he] using hb
    · simpa only[he] using hm
    · simpa only[he] using hc
    · exact hfc x (List.mem_of_mem_drop hx)

theorem edge_injective (n:Nat) (hn:3≤n):Set.InjOn (edgeCars n) (edgeReps n) := by
  intro a ha b hb he
  change a∈edgeReps n at ha
  change b∈edgeReps n at hb
  obtain ⟨sa,⟨ma,ba⟩,fa⟩:=a
  obtain ⟨sb,⟨mb,bb⟩,fb⟩:=b
  have hpa:(ma,ba)∈boundaryPairs ∧ fa∈fillings (n-3):=by
    simpa only[edgeReps,Finset.mem_product,Finset.mem_univ,true_and] using ha
  have hpb:(mb,bb)∈boundaryPairs ∧ fb∈fillings (n-3):=by
    simpa only[edgeReps,Finset.mem_product,Finset.mem_univ,true_and] using hb
  have hu:=block_unique n (edgeCars n (sa,(ma,ba),fa)) _ ma _ mb (by omega)
    (edge_valid n _ hn ha).1 (edge_block n _ hn ha) (by rw[he];exact edge_block n _ hn hb)
  have hmake:ma=mb:=hu.2
  subst mb
  have hstart:=hu.1
  cases sa <;> cases sb
  · simp only[edgeCars,Bool.false_eq_true,if_false] at he
    have he':fa++[ba]=fb++[bb]:=List.append_cancel_right he
    have hf:(fa.length=fb.length):=((fillings_mem _ fa).mp hpa.2).1.trans (((fillings_mem _ fb).mp hpb.2).1.symm)
    obtain ⟨hf,hb⟩:=append_parts_equal fa [ba] fb [bb] hf he'
    have hbe:ba=bb:=(List.cons.inj hb).1
    rw[hf,hbe]
  · simp only[Bool.false_eq_true,if_false,if_true] at hstart;omega
  · simp only[Bool.false_eq_true,if_false,if_true] at hstart;omega
  · simp only[edgeCars,if_true,List.append_assoc,List.singleton_append] at he
    have hh:ba::fa=bb::fb:=List.append_cancel_left he
    obtain ⟨hbe,hf⟩:=List.cons.inj hh
    rw[hbe,hf]

theorem interior_injective (n:Nat) (hn:3≤n):Set.InjOn (interiorCars n) (interiorReps n) := by
  intro a ha b hb he
  change a∈interiorReps n at ha
  change b∈interiorReps n at hb
  obtain ⟨i,⟨ma,ba,ca⟩,fa⟩:=a
  obtain ⟨j,⟨mb,bb,cb⟩,fb⟩:=b
  have hpa:i<n-3 ∧ (ma,ba,ca)∈boundaryTriples ∧ fa∈fillings (n-4):=by
    simpa only[interiorReps,Finset.mem_product,Finset.mem_range] using ha
  have hpb:j<n-3 ∧ (mb,bb,cb)∈boundaryTriples ∧ fb∈fillings (n-4):=by
    simpa only[interiorReps,Finset.mem_product,Finset.mem_range] using hb
  have hu:=block_unique n (interiorCars n (i,(ma,ba,ca),fa)) _ ma _ mb (by omega)
    (interior_valid n _ hn ha).1 (interior_block n _ hn ha) (by rw[he];exact interior_block n _ hn hb)
  have hij:i=j:=by have hh:=hu.1;omega
  have hmake:ma=mb:=hu.2
  subst j;subst mb
  have hla:=((fillings_mem _ fa).mp hpa.2.2).1
  have hlb:=((fillings_mem _ fb).mp hpb.2.2).1
  have hia:i≤fa.length:=by omega
  have hib:i≤fb.length:=by omega
  have hlt:(fa.take i).length=(fb.take i).length:=by rw[List.length_take,List.length_take,Nat.min_eq_left hia,Nat.min_eq_left hib]
  simp only[interiorCars,List.append_assoc,List.singleton_append] at he
  obtain ⟨hpre,hrest⟩:=append_parts_equal (fa.take i) (ba::(List.replicate n ma++(ca::fa.drop i)))
    (fb.take i) (bb::(List.replicate n ma++(cb::fb.drop i))) hlt he
  obtain ⟨hbe,hrest⟩:=List.cons.inj hrest
  have hs:ca::fa.drop i=cb::fb.drop i:=List.append_cancel_left hrest
  obtain ⟨hce,hs⟩:=List.cons.inj hs
  have hf:fa=fb:=by
    calc fa=fa.take i++fa.drop i:=(List.take_append_drop i fa).symm
         _=fb.take i++fb.drop i:=by rw[hpre,hs]
         _=fb:=List.take_append_drop i fb
  rw[hbe,hce,hf]

theorem edge_interior_ne (n:Nat) (a:Bool×(Int×Int)×List Int) (b:Nat×(Int×Int×Int)×List Int)
    (hn:3≤n) (ha:a∈edgeReps n) (hb:b∈interiorReps n):edgeCars n a≠interiorCars n b := by
  intro he
  have hbi:b.1<n-3:=by
    have hh:=Finset.mem_product.mp hb
    exact Finset.mem_range.mp hh.1
  have hu:=block_unique n (edgeCars n a) _ a.2.1.1 _ b.2.1.1 (by omega)
    (edge_valid n a hn ha).1 (edge_block n a hn ha) (by rw[he];exact interior_block n b hn hb)
  have hh:=hu.1
  split_ifs at hh <;>omega

theorem slice_constant (cars:List Int) (lo:Int) (n:Nat) (make:Int)
    (hlo:0≤lo) (hend:lo+n≤Zlength cars)
    (hall:∀j,lo≤j ∧ j<lo+n → Znth j cars 0=make):
    sublist lo (lo+n) cars=List.replicate n make := by
  apply (ListLib.list_eq_ext _ _ 0).mpr
  have hl:Zlength (sublist lo (lo+n) cars)=n:=by
    change ((sublist lo (lo+n) cars).length:Int)=n
    rw[sublist_length lo (lo+n) cars (by omega) hend]
    rw[show lo+(n:Int)-lo=n by omega,Int.toNat_natCast]
  refine ⟨hl.trans (replicate_length n make).symm,?_⟩
  intro i hi
  change 0≤i ∧ i<Zlength (sublist lo (lo+n) cars) at hi
  rw[hl] at hi
  change Znth i (sublist lo (lo+n) cars) 0=Znth i (List.replicate n make) 0
  rw[Znth_sublist 0 lo i (lo+n) cars hlo (by omega)]
  rw[hall (i+lo) (by omega)]
  exact (Znth_repeat_lt 0 n i make (by change 0≤i ∧ i<(n:Int);exact hi)).symm

theorem slice_length (cars:List Int) (lo hi:Int) (hb:0≤lo ∧ lo≤hi) (hh:hi≤Zlength cars):
    Zlength (sublist lo hi cars)=hi-lo := by
  change ((sublist lo hi cars).length:Int)=hi-lo
  rw[sublist_length lo hi cars hb hh,Int.toNat_of_nonneg (by omega)]

theorem zero_length_nil (xs:List Int) (h:Zlength xs=0):xs=[] := by
  apply List.length_eq_zero_iff.mp
  change (xs.length:Int)=0 at h;omega

theorem block_decompose (n:Nat) (cars:List Int) (i make:Int) (h:ParkingBlock n cars i make):
    ∃left right,cars=left++(List.replicate n make++right) ∧ Zlength left=i ∧
      Zlength right=Zlength cars-i-n ∧
      (left=[] ∨ Znth (Zlength left-1) left 0≠make) ∧ (right=[] ∨ Znth 0 right 0≠make) := by
  let left:=sublist 0 i cars
  let right:=sublist (i+n) (Zlength cars) cars
  have hl:Zlength left=i:=by simpa only[Int.sub_zero] using slice_length cars 0 i (by have hh:=h.1;omega) (by have hh:=h.2.1;omega)
  have hr:Zlength right=Zlength cars-i-n:=by
    have hh:=slice_length cars (i+n) (Zlength cars) (by have h0:=h.1;have h1:=h.2.1;omega) (by omega)
    change Zlength right=Zlength cars-(i+n) at hh;omega
  refine ⟨left,right,?_,hl,hr,?_,?_⟩
  · have he:=sublist_split 0 (Zlength cars) i cars (by have hh:=h.1;omega) (by have hh:=h.2.1;omega)
    rw[sublist_self cars (Zlength cars) rfl] at he
    rw[sublist_split i (Zlength cars) (i+n) cars (by have hh:=h.1;omega) ⟨h.2.1,le_refl _⟩,
      slice_constant cars i n make h.1 h.2.1 h.2.2.1] at he
    exact he
  · rcases h.2.2.2.1 with hz|hne
    · left;apply zero_length_nil;omega
    · by_cases hz:i=0
      · left;apply zero_length_nil;omega
      · right
        rw[hl]
        change Znth (i-1) (sublist 0 i cars) 0≠make
        have he:=ListLib.Znth_sublist0 0 (i-1) i cars (by have hh:=h.1;omega)
        exact fun hh=>hne (he.symm.trans hh)
  · rcases h.2.2.2.2 with hz|hne
    · left;apply zero_length_nil;omega
    · by_cases hz:i+n=Zlength cars
      · left;apply zero_length_nil;omega
      · right
        change Znth 0 (sublist (i+n) (Zlength cars) cars) 0≠make
        rw[Znth_sublist 0 (i+n) 0 (Zlength cars) cars (by have hh:=h.1;omega) (by have hh:=h.2.1;omega),Int.zero_add]
        exact hne

theorem exists_snoc (xs:List Int) (h:xs≠[]):∃pre last,xs=pre++[last] := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons a xs ih =>
    by_cases he:xs=[]
    · subst xs;exact ⟨[],a,rfl⟩
    · obtain ⟨pre,last,he⟩:=ih he
      exact ⟨a::pre,last,by rw[he];rfl⟩

theorem snoc_last (xs:List Int) (v:Int):Znth (Zlength (xs++[v])-1) (xs++[v]) 0=v := by
  rw[Zlength_app,Zlength_cons,Zlength_nil]
  rw[show Zlength xs+(0+1)-1=Zlength xs by omega,app_Znth2 0 xs [v] (Zlength xs) (le_refl _),Int.sub_self]
  rfl

theorem cars_represented (n:Nat) (cars:List Int) (hn:3≤n) (h:BeautifulParking n cars):
    (∃r,r∈edgeReps n ∧ edgeCars n r=cars) ∨ (∃r,r∈interiorReps n ∧ interiorCars n r=cars) := by
  obtain ⟨hlen,hcolors,i,make,hblock⟩:=h
  obtain ⟨left,right,hcars,hll,hrl,hlb,hrb⟩:=block_decompose n cars i make hblock
  have hcs:∀x∈(left++(List.replicate n make++right)),1≤x ∧ x≤4:=by
    rw[←hcars];exact Forall.iff_forall_mem.mp hcolors
  have hm:1≤make ∧ make≤4:=hcs make (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨by omega,rfl⟩)))))
  have hleft:∀x∈left,1≤x ∧ x≤4:=fun x hx=>hcs x (List.mem_append.mpr (Or.inl hx))
  have hright:∀x∈right,1≤x ∧ x≤4:=fun x hx=>hcs x (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hx))))
  by_cases hl0:left=[]
  · subst left
    have hi:i=0:=by simpa only[Zlength_nil] using hll.symm
    have hrne:right≠[]:=by intro hh;rw[hh,Zlength_nil] at hrl;omega
    obtain ⟨b,free,hrightEq⟩:=List.exists_cons_of_ne_nil hrne
    subst right
    have hb:1≤b ∧ b≤4:=hright b (List.mem_cons_self)
    have hne:make≠b:=by
      rcases hrb with hh|hh
      · cases hh
      · exact Ne.symm hh
    have hf:free∈fillings (n-3):=by
      apply (fillings_mem _ free).mpr
      refine ⟨?_,fun x hx=>hright x (List.mem_cons_of_mem b hx)⟩
      rw[Zlength_cons] at hrl
      change ((free.length:Int)+1)=Zlength cars-i-(n:Int) at hrl
      omega
    left
    refine ⟨(true,(make,b),free),?_,?_⟩
    · simp only[edgeReps,Finset.mem_product,Finset.mem_univ,true_and]
      exact ⟨(boundaryPairs_mem make b).mpr ⟨hm,hb,hne⟩,hf⟩
    · simpa only[edgeCars,if_true,List.nil_append,List.append_assoc,List.singleton_append] using hcars.symm
  · obtain ⟨pre,b,hleftEq⟩:=exists_snoc left hl0
    subst left
    have hb:1≤b ∧ b≤4:=hleft b (List.mem_append.mpr (Or.inr (List.mem_cons_self)))
    have hmb:make≠b:=by
      rcases hlb with hh|hh
      · have he:=congrArg List.length hh;simp only[List.length_append,List.length_cons,List.length_nil] at he;omega
      · rw[snoc_last] at hh;exact Ne.symm hh
    by_cases hr0:right=[]
    · subst right
      have hp:pre∈fillings (n-3):=by
        apply (fillings_mem _ pre).mpr
        refine ⟨?_,fun x hx=>hleft x (List.mem_append.mpr (Or.inl hx))⟩
        rw[Zlength_nil] at hrl
        rw[Zlength_app,Zlength_cons,Zlength_nil] at hll
        change (pre.length:Int)+ (0+1)=i at hll
        omega
      left
      refine ⟨(false,(make,b),pre),?_,?_⟩
      · simp only[edgeReps,Finset.mem_product,Finset.mem_univ,true_and]
        exact ⟨(boundaryPairs_mem make b).mpr ⟨hm,hb,hmb⟩,hp⟩
      · simpa only[edgeCars,Bool.false_eq_true,if_false,List.append_nil] using hcars.symm
    · obtain ⟨c,post,hrightEq⟩:=List.exists_cons_of_ne_nil hr0
      subst right
      have hc:1≤c ∧ c≤4:=hright c (List.mem_cons_self)
      have hmc:make≠c:=by
        rcases hrb with hh|hh
        · cases hh
        · exact Ne.symm hh
      have hpre:Zlength pre=i-1:=by rw[Zlength_app,Zlength_cons,Zlength_nil] at hll;omega
      have hpost:Zlength post=(n:Int)-3-i:=by rw[Zlength_cons] at hrl;omega
      have hf:(pre++post)∈fillings (n-4):=by
        apply (fillings_mem _ _).mpr
        constructor
        · have hpl:=Zlength_nonneg post
          change (pre.length:Int)=i-1 at hpre
          change (post.length:Int)=(n:Int)-3-i at hpost
          rw[List.length_append];omega
        · intro x hx;rcases List.mem_append.mp hx with hx|hx
          · exact hleft x (List.mem_append.mpr (Or.inl hx))
          · exact hright x (List.mem_cons_of_mem c hx)
      right
      refine ⟨(pre.length,(make,b,c),pre++post),?_,?_⟩
      · simp only[interiorReps,Finset.mem_product,Finset.mem_range]
        refine ⟨?_,(boundaryTriples_mem make b c).mpr ⟨hm,hb,hc,hmb,hmc⟩,hf⟩
        have hpl:=Zlength_nonneg post
        change (pre.length:Int)=i-1 at hpre
        omega
      · simp only[interiorCars,List.take_left,List.drop_left]
        simpa only[List.append_assoc,List.singleton_append] using hcars.symm

theorem cars_partition (n:Nat) (hn:3≤n):
    validCars n=(edgeReps n).image (edgeCars n) ∪ (interiorReps n).image (interiorCars n) := by
  classical
  ext cars
  rw[validCars_mem n cars (by omega),Finset.mem_union]
  constructor
  · intro h
    rcases cars_represented n cars hn h with ⟨r,hr,he⟩|⟨r,hr,he⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨r,hr,he⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨r,hr,he⟩)
  · rintro (he|he)
    · obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp he
      exact edge_valid n r hn hr
    · obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp he
      exact interior_valid n r hn hr

theorem cars_card (n:Nat) (hn:3≤n):(validCars n).card=24*4^(n-3)+(n-3)*36*4^(n-4) := by
  classical
  have hd:Disjoint ((edgeReps n).image (edgeCars n)) ((interiorReps n).image (interiorCars n)):=by
    apply Finset.disjoint_left.mpr
    intro cars ha hb
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp ha
    obtain ⟨b,hb,he'⟩:=Finset.mem_image.mp hb
    exact edge_interior_ne n a b hn ha hb (he.trans he'.symm)
  rw[cars_partition n hn,Finset.card_union_of_disjoint hd,
    (Finset.card_image_iff.mpr (edge_injective n hn)),
    (Finset.card_image_iff.mpr (interior_injective n hn)),edgeReps_card,interiorReps_card]

theorem closed_form (n:Int) (hn:3≤n):
    Spec n (24*(4:Int)^(n.toNat-3)+(n-3)*36*(4:Int)^(n.toNat-4)) := by
  have hcast:(n.toNat:Int)=n:=Int.toNat_of_nonneg (by omega)
  have hcard:(validCars n).card=24*4^(n.toNat-3)+(n.toNat-3)*36*4^(n.toNat-4):=by
    simpa only[hcast] using cars_card n.toNat (by omega)
  unfold Spec
  rw[hcard]
  simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw[show ((n.toNat-3:Nat):Int)=n-3 by omega]

theorem pow_nat (e:Int) (he:0≤e):Z.pow 4 e=(4:Int)^e.toNat := by
  cases e with
  | ofNat n => rfl
  | negSucc n => omega
theorem pow_bounds (e:Int) (b:Nat) (he:0≤e ∧ e≤b):1≤Z.pow 4 e ∧ Z.pow 4 e≤(4:Int)^b := by
  rw[pow_nat e he.1]
  constructor
  · have hp:0<(4:Int)^e.toNat:=pow_pos (by omega) _
    omega
  · exact pow_le_pow_right₀ (by omega) (by omega)
theorem pow_step (e:Int) (he:0≤e):Z.pow 4 (e+1)=Z.pow 4 e*4 := by
  rw[pow_nat (e+1) (by omega),pow_nat e he,show (e+1).toNat=e.toNat+1 by omega,pow_succ]
theorem closed_form_c (n:Int) (hn:4≤n):Spec n (24*Z.pow 4 (n-3)+(n-3)*36*Z.pow 4 (n-4)) := by
  rw[pow_nat (n-3) (by omega),pow_nat (n-4) (by omega)]
  rw[show (n-3).toNat=n.toNat-3 by omega,show (n-4).toNat=n.toNat-4 by omega]
  exact closed_form n (by omega)
theorem closed_form_three:Spec 3 24 := by
  simpa only[Int.toNat_ofNat,Nat.sub_self,Nat.sub_eq_zero_of_le (by omega : 3≤4),pow_zero,Int.sub_self,mul_zero,zero_mul,mul_one,add_zero] using closed_form 3 (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib
