import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.MaxMin

namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

def SightseeingInputsBounded (n m:Int) (dist times origins destinations:List Int) : Prop :=
  (2≤n ∧ n≤1000) ∧ (1≤m ∧ m≤10000) ∧ Zlength dist=n-1 ∧
  Zlength times=m ∧ Zlength origins=m ∧ Zlength destinations=m ∧
  (∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0 ∧ Znth e dist 0≤100) ∧
  (∀p,0≤p ∧ p<m → (0≤Znth p times 0 ∧ Znth p times 0≤100000) ∧
    (1≤Znth p origins 0 ∧ Znth p origins 0<Znth p destinations 0) ∧ Znth p destinations 0≤n)
def LatestAtStation (m:Int) (times origins:List Int) (station latest:Int) : Prop :=
  max_value_of_subset_with_default (·≤·)
    (fun p => (0≤p ∧ p<m) ∧ Znth p origins 0=station+1) (fun p => Znth p times 0) 0 latest
def LatestDepartures (n m:Int) (times origins latest:List Int) : Prop :=
  Zlength latest=n ∧ ∀s,0≤s ∧ s<n → LatestAtStation m times origins s (Znth s latest 0)
def DestinationCounts (n m:Int) (destinations counts:List Int) : Prop :=
  Zlength counts=n ∧ ∀s,0≤s ∧ s<n → Znth s counts 0=
    SumLib.sum (fun p:Int => (0≤p ∧ p<m) ∧ Znth p destinations 0=s+1)
      (_finite := finite_Z_range' 0 m (fun p => Znth p destinations 0=s+1)) (fun _ => (1:Int))
def FeasibleBoostedDistances (n budget:Int) (initial_dist final_dist:List Int) : Prop :=
  Zlength final_dist=n-1 ∧
  Forall2 (fun f i => 0≤f ∧ f≤i)
    ((Zrange 0 (n-1)).map (fun e => Znth e final_dist 0))
    ((Zrange 0 (n-1)).map (fun e => Znth e initial_dist 0)) ∧
  SumLib.sum (fun e => 0≤e ∧ e<n-1) (fun e => Znth e initial_dist 0-Znth e final_dist 0)≤budget
def StationDeparture (arrivals latest:List Int) (station departure:Int) : Prop :=
  max_value_of_subset_with_default (·≤·) (fun c => c=Znth station latest 0)
    (fun c => c) (Znth station arrivals 0) departure
def BusArrivalSchedule (n:Int) (dist latest arrivals:List Int) : Prop :=
  Zlength arrivals=n ∧ Znth 0 arrivals 0=0 ∧ ∀s,0≤s ∧ s<n-1 →
    ∃d,StationDeparture arrivals latest s d ∧ Znth (s+1) arrivals 0=d+Znth s dist 0
def PassengerTravelTotal (m:Int) (times destinations arrivals:List Int) (total:Int) : Prop :=
  total=SumLib.sum (fun p => 0≤p ∧ p<m)
    (fun p => Znth (Znth p destinations 0-1) arrivals 0-Znth p times 0)
def SightseeingCandidateTotal (n m budget:Int) (initial_dist times origins destinations:List Int)
    (total:Int) : Prop :=
  ∃final_dist latest arrivals,LatestDepartures n m times origins latest ∧
    FeasibleBoostedDistances n budget initial_dist final_dist ∧
    BusArrivalSchedule n final_dist latest arrivals ∧ PassengerTravelTotal m times destinations arrivals total
def SightseeingMinimumTotal (n m budget:Int) (initial_dist times origins destinations:List Int)
    (answer:Int) : Prop :=
  min_value_of_subset (·≤·) (SightseeingCandidateTotal n m budget initial_dist times origins destinations)
    (fun t => t) answer
def StationSummaryState (n m:Int) (times origins destinations latest counts:List Int) : Prop :=
  LatestDepartures n m times origins latest ∧ DestinationCounts n m destinations counts
def CanonicalBusState (n m:Int) (times origins destinations dist latest counts arrivals:List Int) : Prop :=
  StationSummaryState n m times origins destinations latest counts ∧ BusArrivalSchedule n dist latest arrivals
def WorkspacesZeroPrefix (latest counts:List Int) (processed:Int) : Prop :=
  Forall (fun x => x=0) (sublist 0 processed latest) ∧ Forall (fun x => x=0) (sublist 0 processed counts)
def LatestAtStationPrefix (m:Int) (times origins:List Int) (processed station latest:Int) : Prop :=
  max_value_of_subset_with_default (·≤·)
    (fun p => (0≤p ∧ p<processed) ∧ p<m ∧ Znth p origins 0=station+1)
    (fun p => Znth p times 0) 0 latest
def PassengerAggregationPrefix (n m:Int) (times origins destinations:List Int) (processed:Int)
    (latest counts:List Int) : Prop :=
  (∀s,0≤s ∧ s<n → LatestAtStationPrefix m times origins processed s (Znth s latest 0)) ∧
  (∀s,0≤s ∧ s<n → Znth s counts 0=
    SumLib.sum (fun p:Int => (0≤p ∧ p<processed) ∧ p<m ∧ Znth p destinations 0=s+1)
      (_finite := finite_Z_range' 0 processed (fun p => p<m ∧ Znth p destinations 0=s+1)) (fun _ => (1:Int)))
def ArrivalSimulationPrefix (n:Int) (dist latest arrivals:List Int) (processed next_arrival:Int) : Prop :=
  (∀s,0≤s ∧ s<processed → (s=0 ∧ Znth s arrivals 0=0) ∨
    (0<s ∧ ∃d,StationDeparture arrivals latest (s-1) d ∧ Znth s arrivals 0=d+Znth (s-1) dist 0)) ∧
  ((processed=0 ∧ next_arrival=0) ∨ (0<processed ∧ ∃d,
    StationDeparture arrivals latest (processed-1) d ∧ next_arrival=d+Znth (processed-1) dist 0))
def MarginalBenefitScan (counts latest arrivals:List Int) (edge next_station benefit:Int) : Prop :=
  benefit=SumLib.sum (fun s => edge+1≤s ∧ s<next_station) (fun s => Znth s counts 0) ∧
  Forall2 (·<·) ((Zrange (edge+1) next_station).map (fun s => Znth s latest 0))
    ((Zrange (edge+1) next_station).map (fun s => Znth s arrivals 0))
def EdgeMarginalBenefit (n:Int) (counts latest arrivals:List Int) (edge benefit:Int) : Prop :=
  ∃stop,(edge+2≤stop ∧ stop≤n) ∧
    Forall2 (·<·) ((Zrange (edge+1) (stop-1)).map (fun s => Znth s latest 0))
      ((Zrange (edge+1) (stop-1)).map (fun s => Znth s arrivals 0)) ∧
    (stop=n ∨ Znth (stop-1) arrivals 0≤Znth (stop-1) latest 0) ∧
    benefit=SumLib.sum (fun s => edge+1≤s ∧ s<stop) (fun s => Znth s counts 0)
def EligibleEdgeBenefit (n:Int) (dist counts latest arrivals:List Int) (scanned:Int) (choice:Int×Int) : Prop :=
  (0≤choice.1 ∧ choice.1<scanned) ∧ choice.1<n-1 ∧ 0<Znth choice.1 dist 0 ∧
    EdgeMarginalBenefit n counts latest arrivals choice.1 choice.2
def EdgeChoicePrefix (n:Int) (dist counts latest arrivals:List Int) (scanned best position:Int) : Prop :=
  max_value_of_subset_with_default (·≤·) (EligibleEdgeBenefit n dist counts latest arrivals scanned)
    Prod.snd 0 best ∧ ((best=0 ∧ position= -1) ∨
    EligibleEdgeBenefit n dist counts latest arrivals scanned (position,best))
def BestBoostChoice (n:Int) (dist counts latest arrivals:List Int) (best position:Int) : Prop :=
  EdgeChoicePrefix n dist counts latest arrivals (n-1) best position

def ArrivalRepairProgress (n:Int) (old_dist old_arrivals new_dist new_arrivals latest:List Int)
    (edge next_station:Int) : Prop :=
  (∀e,0≤e ∧ e<n-1 → Znth e new_dist 0=if e=edge then Znth e old_dist 0-1 else Znth e old_dist 0) ∧
  Forall2 Eq ((Zrange 0 (edge+1)).map (fun s => Znth s new_arrivals 0))
    ((Zrange 0 (edge+1)).map (fun s => Znth s old_arrivals 0)) ∧
  Forall2 (fun c p => c=p.1-1 ∧ p.2≤c)
    ((Zrange (edge+1) next_station).map (fun s => Znth s new_arrivals 0))
    ((Zrange (edge+1) next_station).map (fun s => (Znth s old_arrivals 0,Znth s latest 0))) ∧
  Forall2 Eq ((Zrange next_station n).map (fun s => Znth s new_arrivals 0))
    ((Zrange next_station n).map (fun s => Znth s old_arrivals 0))
def ArrivalRepairOutcome (n:Int) (old_dist old_arrivals new_dist new_arrivals latest:List Int)
    (edge:Int) : Prop :=
  ∃stop,(edge+1≤stop ∧ stop≤n) ∧
  (∀e,0≤e ∧ e<n-1 → Znth e new_dist 0=if e=edge then Znth e old_dist 0-1 else Znth e old_dist 0) ∧
  Forall2 Eq ((Zrange 0 (edge+1)).map (fun s => Znth s new_arrivals 0))
    ((Zrange 0 (edge+1)).map (fun s => Znth s old_arrivals 0)) ∧
  Forall2 (fun c p => c=p.1-1 ∧ p.2≤c)
    ((Zrange (edge+1) stop).map (fun s => Znth s new_arrivals 0))
    ((Zrange (edge+1) stop).map (fun s => (Znth s old_arrivals 0,Znth s latest 0))) ∧
  ((stop=n ∧ Forall2 (fun c p => c=p-1)
    ((Zrange (edge+1) n).map (fun s => Znth s new_arrivals 0))
    ((Zrange (edge+1) n).map (fun s => Znth s old_arrivals 0))) ∨
  (stop<n ∧ Znth stop new_arrivals 0=Znth stop old_arrivals 0-1 ∧
    Znth stop new_arrivals 0<Znth stop latest 0 ∧
    Forall2 Eq ((Zrange (stop+1) n).map (fun s => Znth s new_arrivals 0))
      ((Zrange (stop+1) n).map (fun s => Znth s old_arrivals 0))))
def BoosterProgress (n m budget remaining:Int) (initial_dist times origins destinations:List Int)
    (dist latest counts arrivals:List Int) : Prop :=
  LatestDepartures n m times origins latest ∧ DestinationCounts n m destinations counts ∧
  FeasibleBoostedDistances n (budget-remaining) initial_dist dist ∧ BusArrivalSchedule n dist latest arrivals ∧
  ∃current_total,PassengerTravelTotal m times destinations arrivals current_total ∧
    SightseeingMinimumTotal n m (budget-remaining) initial_dist times origins destinations current_total
def OptimizedBusState (n m budget:Int) (initial_dist times origins destinations:List Int)
    (dist latest counts arrivals:List Int) : Prop :=
  LatestDepartures n m times origins latest ∧ DestinationCounts n m destinations counts ∧
  FeasibleBoostedDistances n budget initial_dist dist ∧ BusArrivalSchedule n dist latest arrivals ∧
  ∃optimum,PassengerTravelTotal m times destinations arrivals optimum ∧
    SightseeingMinimumTotal n m budget initial_dist times origins destinations optimum
def SelectedExchangeCertificate (n m budget remaining:Int) (initial_dist times origins destinations:List Int)
    (dist latest counts arrivals:List Int) (best:Int) : Prop :=
  0≤best ∧ ∃current_total,PassengerTravelTotal m times destinations arrivals current_total ∧
    ∀candidate_total,SightseeingCandidateTotal n m (budget-remaining+1)
      initial_dist times origins destinations candidate_total → current_total-best≤candidate_total
def TravelSumPrefix (m:Int) (times destinations arrivals:List Int) (processed total:Int) : Prop :=
  total=SumLib.sum (fun p => (0≤p ∧ p<processed) ∧ p<m)
    (fun p => Znth (Znth p destinations 0-1) arrivals 0-Znth p times 0)
end
end SightseeingBus
