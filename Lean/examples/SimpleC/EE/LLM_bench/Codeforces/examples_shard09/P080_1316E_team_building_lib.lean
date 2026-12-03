import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.MaxMin
import SumLib.ZRange
namespace CF09P080
open AUXLib MaxMinLib SumLib
noncomputable section

def TeamChoice (aud:List Int) (skill:List (List Int)) (k score:Int) : Prop :=
  ∃players audience:List Int,
    Zlength players=Zlength (Znth 0 skill []) ∧ Zlength audience=k ∧
    (players++audience).Nodup ∧ Forall (fun i => 0≤i ∧ i<Zlength aud) (players++audience) ∧
    score=(((Zrange 0 (Zlength players)).zip players).map (fun q => Znth q.1 (Znth q.2 skill []) 0)).foldr (·+·) 0+
      (audience.map (fun i => Znth i aud 0)).foldr (·+·) 0
def Pre (k:Int) (aud:List Int) (skill:List (List Int)) : Prop :=
  Zlength skill=Zlength aud ∧ ∃p:Int,p+k≤Zlength aud ∧ Zlength skill=Zlength aud ∧ Forall (fun row => Zlength row=p) skill
def Spec (k:Int) (aud:List Int) (skill:List (List Int)) (out:Int) : Prop :=
  max_value_of_subset (·≤·) (TeamChoice aud skill k) id out
def BitCount (v count:Int) : Prop := count=((Zrange 0 32).map (fun bit => if Z.testbit v bit then 1 else 0)).foldr (·+·) 0
def PeoplePermutation (a o a' o':List Int) : Prop := (a.zip o).Perm (a'.zip o')
def PeopleHeapParentsFrom (a:List Int) (lo hi:Int) : Prop :=
  ∀child:Int,1≤child ∧ child≤hi → lo≤(child-1)/2 → Znth child a 0≤Znth ((child-1)/2) a 0
def PeopleHeapOrderedExceptAt (a:List Int) (lo hi bad:Int) : Prop :=
  ∀child:Int,1≤child ∧ child≤hi → lo≤(child-1)/2 → (child-1)/2≠bad → Znth child a 0≤Znth ((child-1)/2) a 0
def BitCountProgress (original remaining count:Int) : Prop :=
  ∃consumed:Int,(0≤consumed ∧ consumed≤32) ∧ remaining=Z.shiftr original consumed ∧
    count=((Zrange 0 consumed).map (fun bit => if Z.testbit original bit then 1 else 0)).foldr (·+·) 0
def PeopleSiftProgress (a0 o0 a o:List Int) (root0 root hi n:Int) : Prop :=
  PeoplePermutation a0 o0 a o ∧ sublist (hi+1) n a=sublist (hi+1) n a0 ∧
  sublist (hi+1) n o=sublist (hi+1) n o0 ∧ PeopleHeapOrderedExceptAt a root0 hi root ∧
  (root=root0 ∨ ((2*root+1≤hi → Znth (2*root+1) a 0≤Znth ((root-1)/2) a 0) ∧
    (2*root+2≤hi → Znth (2*root+2) a 0≤Znth ((root-1)/2) a 0)))
def PeopleSelectedLargerChild (a:List Int) (root hi child:Int) : Prop :=
  (child=2*root+1 ∨ child=2*root+2) ∧ child≤hi ∧
  (2*root+1≤hi → Znth (2*root+1) a 0≤Znth child a 0) ∧
  (2*root+2≤hi → Znth (2*root+2) a 0≤Znth child a 0)
def PeopleHeapBuildState (a0 o0 a o:List Int) (root n:Int) : Prop :=
  PeoplePermutation a0 o0 a o ∧ PeopleHeapParentsFrom a (root+1) (n-1)
def PeopleHeapSortState (a0 o0 a o:List Int) (hi:Int) : Prop :=
  PeoplePermutation a0 o0 a o ∧ PeopleHeapParentsFrom a 0 hi ∧
  ListLib.increasing (sublist (hi+1) (Zlength a) a) ∧
  ∀left right:Int,0≤left ∧ left≤hi → hi<right ∧ right<Zlength a → Znth left a 0≤Znth right a 0
def SortedPeopleState (a0 o0 a o:List Int) : Prop :=
  Zlength a=Zlength a0 ∧ Zlength o=Zlength o0 ∧ PeoplePermutation a0 o0 a o ∧
  ListLib.increasing a ∧ ∀q:Int,0≤q ∧ q<Zlength o →
    (0≤Znth q o 0 ∧ Znth q o 0<Zlength a0) ∧ Znth q a 0=Znth (Znth q o 0) a0 0
def TeamNegInf : Int := -((2:Int)^60)
def AllTeamNegInf (values:List Int) : Prop := Forall (fun value => value=TeamNegInf) values
def ProcessedPerson (order:List Int) (processed person:Int) : Prop :=
  ∃step:Int,(0≤step ∧ step<processed) ∧ person=Znth (Zlength order-1-step) order 0
def AssignmentsMatchMask (positions mask:Int) (assignments:List (Int×Int)) : Prop :=
  (assignments.map Prod.fst).Nodup ∧ ∀role:Int,0≤role ∧ role<positions →
    (Z.testbit mask role=true ↔ ∃person:Int,(role,person)∈assignments)
def AssignmentScore (skill:List (List Int)) (assignments:List (Int×Int)) : Int :=
  (assignments.map (fun a => Znth a.1 (Znth a.2 skill []) 0)).foldr (·+·) 0
def AudienceScore (aud:List Int) (people:List Int) : Int := (people.map (fun p => Znth p aud 0)).foldr (·+·) 0
def TeamPrefixChoice (aud:List Int) (skill:List (List Int)) (order:List Int)
    (positions limit processed mask score:Int) : Prop :=
  (0≤mask ∧ mask<Z.pow 2 positions) ∧ ∃assignments:List (Int×Int),∃people:List Int,
    AssignmentsMatchMask positions mask assignments ∧ (assignments.map Prod.snd++people).Nodup ∧
    Forall (ProcessedPerson order processed) (assignments.map Prod.snd++people) ∧
    Zlength people=min limit (processed-Zlength assignments) ∧
    score=AssignmentScore skill assignments+AudienceScore aud people
def TeamDPCell (aud:List Int) (skill:List (List Int)) (order:List Int)
    (positions limit processed mask value:Int) : Prop :=
  max_value_of_subset (·≤·) (TeamPrefixChoice aud skill order positions limit processed mask) id value ∨
  (value=TeamNegInf ∧ ∀score:Int,¬TeamPrefixChoice aud skill order positions limit processed mask score)
def TeamDPTable (aud:List Int) (skill:List (List Int)) (order:List Int)
    (positions limit processed:Int) (values:List Int) : Prop :=
  ∀mask:Int,0≤mask ∧ mask<Z.pow 2 positions → TeamDPCell aud skill order positions limit processed mask (Znth mask values TeamNegInf)
def TeamTransitionCandidate (aud order:List Int) (skill:List (List Int))
    (positions limit processed:Int) (old:List Int) (source_limit target score:Int) : Prop :=
  ∃source source_score:Int,(0≤source ∧ source<source_limit) ∧ source_score=Znth source old TeamNegInf ∧
    source_score≠TeamNegInf ∧ ((target=source ∧ score=source_score) ∨
    (∃used:Int,BitCount source used ∧ processed-used<limit ∧ target=source ∧ score=source_score+Znth (Zlength aud-1-processed) aud 0) ∨
    (∃role:Int,(0≤role ∧ role<positions) ∧ Z.testbit source role=false ∧ target=Z.lor source (Z.pow 2 role) ∧
      score=source_score+Znth role (Znth (Znth (Zlength order-1-processed) order 0) skill []) 0))
def TeamNextRowProgress (aud order:List Int) (skill:List (List Int))
    (positions limit processed:Int) (old next:List Int) (source_limit:Int) : Prop :=
  ∀target:Int,0≤target ∧ target<Z.pow 2 positions →
    (max_value_of_subset (·≤·) (TeamTransitionCandidate aud order skill positions limit processed old source_limit target) id (Znth target next TeamNegInf) ∨
    (Znth target next TeamNegInf=TeamNegInf ∧ ∀score:Int,¬TeamTransitionCandidate aud order skill positions limit processed old source_limit target score))
def TeamCurrentSourceCandidate (aud order:List Int) (skill:List (List Int))
    (positions limit processed:Int) (old:List Int) (source roles_scanned target score:Int) : Prop :=
  let source_score:=Znth source old TeamNegInf
  source_score≠TeamNegInf ∧ ((target=source ∧ score=source_score) ∨
    (∃used:Int,BitCount source used ∧ processed-used<limit ∧ target=source ∧ score=source_score+Znth (Zlength aud-1-processed) aud 0) ∨
    (∃role:Int,(0≤role ∧ role<roles_scanned) ∧ Z.testbit source role=false ∧ target=Z.lor source (Z.pow 2 role) ∧
      score=source_score+Znth role (Znth (Znth (Zlength order-1-processed) order 0) skill []) 0))
def TeamRoleUpdateProgress (aud order:List Int) (skill:List (List Int))
    (positions limit processed:Int) (old next:List Int) (source roles_scanned:Int) : Prop :=
  ∀target:Int,0≤target ∧ target<Z.pow 2 positions →
    (max_value_of_subset (·≤·) (fun score => TeamTransitionCandidate aud order skill positions limit processed old source target score ∨
      TeamCurrentSourceCandidate aud order skill positions limit processed old source roles_scanned target score) id (Znth target next TeamNegInf) ∨
    (Znth target next TeamNegInf=TeamNegInf ∧ ∀score:Int,¬(TeamTransitionCandidate aud order skill positions limit processed old source target score ∨
      TeamCurrentSourceCandidate aud order skill positions limit processed old source roles_scanned target score)))
def TeamCopyPrefix (source destination:List Int) (copied:Int) : Prop :=
  ∀mask:Int,0≤mask ∧ mask<copied → Znth mask destination TeamNegInf=Znth mask source TeamNegInf
def BoundedAssignmentsMatchMask (positions mask:Int) (assignments:List (Int×Int)) : Prop :=
  AssignmentsMatchMask positions mask assignments ∧ Forall (fun a => 0≤a.1 ∧ a.1<positions) assignments
def BoundedTeamPrefixChoice (aud:List Int) (skill:List (List Int)) (order:List Int)
    (positions limit processed mask score:Int) : Prop :=
  (0≤mask ∧ mask<Z.pow 2 positions) ∧ ∃assignments:List (Int×Int),∃people:List Int,
    BoundedAssignmentsMatchMask positions mask assignments ∧ (assignments.map Prod.snd++people).Nodup ∧
    Forall (ProcessedPerson order processed) (assignments.map Prod.snd++people) ∧
    Zlength people=min limit (processed-Zlength assignments) ∧
    score=AssignmentScore skill assignments+AudienceScore aud people
def BoundedTeamDPCell (aud:List Int) (skill:List (List Int)) (order:List Int)
    (positions limit processed mask value:Int) : Prop :=
  max_value_of_subset (·≤·) (BoundedTeamPrefixChoice aud skill order positions limit processed mask) id value ∨
  (value=TeamNegInf ∧ ∀score:Int,¬BoundedTeamPrefixChoice aud skill order positions limit processed mask score)
def BoundedTeamDPTable (aud:List Int) (skill:List (List Int)) (order:List Int)
    (positions limit processed:Int) (values:List Int) : Prop :=
  ∀mask:Int,0≤mask ∧ mask<Z.pow 2 positions → BoundedTeamDPCell aud skill order positions limit processed mask (Znth mask values TeamNegInf)
abbrev BoundedTeamNextRowProgress := TeamNextRowProgress
abbrev BoundedTeamRoleUpdateProgress := TeamRoleUpdateProgress
abbrev BoundedTeamCopyPrefix := TeamCopyPrefix
end
end CF09P080
