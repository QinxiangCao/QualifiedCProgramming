import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib
open AUXLib

def keepNonA (c : Int) : Bool := decide (c≠97)
def GeneratesHatedAString (source given : List Int) : Prop := given=source++source.filter keepNonA
def Pre (given : List Int) : Prop := (1≤Zlength given ∧ Zlength given≤100000) ∧ Forall (fun c=>97≤c ∧ c≤122) given
def Spec (given : List Int) (out : Option (List Int)) : Prop :=
  (∃ source,out=some source ∧ GeneratesHatedAString source given) ∨ (out=none ∧ ∀ source,¬GeneratesHatedAString source given)
def FilteredPrefix (given : List Int) (i : Int) (filtered : List Int) : Prop := filtered=(sublist 0 i given).filter keepNonA
def NoAInterval (given : List Int) (lo hi : Int) : Prop := ∀ j,lo≤j ∧ j<hi → Znth j given 0≠97
def MatchedSuffixPrefix (filtered given : List Int) (pref matched : Int) : Prop := ∀ j,0≤j ∧ j<matched → Znth j filtered 0=Znth (pref+j) given 0

theorem keep_iff (c : Int) : keepNonA c=true ↔ c≠97 := by simp only [keepNonA,decide_eq_true_eq]
theorem filtered_step_non_a (given : List Int) (i : Int) (filtered : List Int)
    (hi : 0≤i ∧ i<Zlength given) (hc : Znth i given 0≠97) (hf : FilteredPrefix given i filtered) :
    FilteredPrefix given (i+1) (filtered++[Znth i given 0]) := by
  unfold FilteredPrefix at *
  rw [sublist_split 0 (i+1) i given (by omega) (by omega),sublist_single 0 i given hi,List.filter_append]
  rw [List.filter_cons,if_pos ((keep_iff _).mpr hc)]
  simp only [List.filter_nil,hf]
theorem filtered_step_a (given : List Int) (i : Int) (filtered : List Int)
    (hi : 0≤i ∧ i<Zlength given) (hc : Znth i given 0=97) (hf : FilteredPrefix given i filtered) :
    FilteredPrefix given (i+1) filtered := by
  unfold FilteredPrefix at *
  rw [sublist_split 0 (i+1) i given (by omega) (by omega),sublist_single 0 i given hi,List.filter_append]
  have hk : keepNonA (Znth i given 0)=false := by rw [hc];rfl
  simp only [List.filter_cons,hk,Bool.false_eq_true,reduceIte,List.filter_nil,List.append_nil]
  exact hf

theorem land_one_mod (z : Int) : Z.land z 1=z%2 := by
  have h := Z.land_ones z 1 (by omega)
  change Z.land z 1=Z.modulo z 2 at h
  rw [h]
  exact Int.fmod_eq_emod_of_nonneg _ (by omega)
theorem even_quot_half (k : Int) (hk : 0≤k) (he : Z.land k 1=0) :
    0≤Z.quot k 2 ∧ k=2*Z.quot k 2 ∧ Z.quot k 2≤k := by
  rw [land_one_mod] at he
  unfold Z.quot
  rw [Int.tdiv_eq_ediv_of_nonneg hk]
  omega

theorem filter_idem (l : List Int) : (l.filter keepNonA).filter keepNonA=l.filter keepNonA := by
  rw [List.filter_filter]
  simp only [Bool.and_self]

theorem generates_filter_twice (source given : List Int) (hg : GeneratesHatedAString source given) :
    given.filter keepNonA=source.filter keepNonA++source.filter keepNonA ∧
    Zlength (given.filter keepNonA)=2*Zlength (source.filter keepNonA) := by
  rw [hg,List.filter_append,filter_idem]
  constructor
  · rfl
  · rw [Zlength_app];omega

theorem filter_contains_no_a (l : List Int) (j : Int) (hj : 0≤j ∧ j<Zlength (l.filter keepNonA)) :
    Znth j (l.filter keepNonA) 0≠97 := by
  have hf : Forall (fun c : Int=>c≠97) (l.filter keepNonA) := by
    apply Forall.iff_forall_mem.mpr
    intro c hc
    exact (keep_iff c).mp (List.mem_filter.mp hc).2
  exact (Forall_Znth _ 0 _).mp hf j hj

theorem generates_shape (source given : List Int) (hg : GeneratesHatedAString source given) :
    Zlength given=Zlength source+Zlength (source.filter keepNonA) ∧
    (∀ j,0≤j ∧ j<Zlength (source.filter keepNonA) → Znth (Zlength source+j) given 0=Znth j (source.filter keepNonA) 0) ∧
    (∀ j,0≤j ∧ j<Zlength (source.filter keepNonA) → Znth j (given.filter keepNonA) 0=Znth j (source.filter keepNonA) 0) := by
  rw [hg]
  refine ⟨Zlength_app _ _,?_,?_⟩
  · intro j hj
    rw [ListLib.app_Znth2 0 source _ _ (by change Zlength source≤Zlength source+j;omega)]
    change Znth (Zlength source+j-Zlength source) (source.filter keepNonA) 0=Znth j (source.filter keepNonA) 0
    rw [show Zlength source+j-Zlength source=j by omega]
  · intro j hj
    rw [List.filter_append]
    exact ListLib.app_Znth1 0 (source.filter keepNonA) ((source.filter keepNonA).filter keepNonA) j hj

theorem filter_no_a_interval (given : List Int) (lo hi : Int) (hl : 0≤lo ∧ lo≤hi) (hh : hi≤Zlength given)
    (hn : NoAInterval given lo hi) : (sublist lo hi given).filter keepNonA=sublist lo hi given := by
  apply List.filter_eq_self.mpr
  have hf : Forall (fun c=>keepNonA c=true) (sublist lo hi given) := by
    apply (Forall_Znth _ 0 _).mpr
    intro j hj
    have hlen : Zlength (sublist lo hi given)=hi-lo := ListLib.Zlength_sublist _ _ _ hl hh
    apply (keep_iff _).mpr
    rw [Znth_sublist 0 lo j hi given (by omega) (by omega)]
    exact hn _ (by omega)
  exact Forall.iff_forall_mem.mp hf

theorem matched_result_shape (given : List Int) (n pref suffix : Int) (filtered : List Int)
    (hn : n=Zlength given) (hp : 0≤pref ∧ pref≤n) (hs : 0≤suffix) (hpe : pref=n-suffix)
    (hf : Zlength filtered=2*suffix) (hfiltered : FilteredPrefix given n filtered)
    (hno : NoAInterval given pref n) (hmatch : MatchedSuffixPrefix filtered given pref suffix) :
    GeneratesHatedAString (sublist 0 pref given) given := by
  let result := sublist 0 pref given
  let tail := sublist pref n given
  have hsplit : given=result++tail := by
    have h := sublist_split 0 n pref given (by omega) (by omega)
    rw [sublist_self given n hn] at h
    exact h
  have htlen : Zlength tail=suffix := by
    change Zlength (sublist pref n given)=suffix
    have hl : Zlength (sublist pref n given)=n-pref := ListLib.Zlength_sublist pref n given hp (by change n≤Zlength given;omega)
    omega
  have htfilter : tail.filter keepNonA=tail := filter_no_a_interval _ _ _ hp (by omega) hno
  have hfeq : filtered=given.filter keepNonA := by
    unfold FilteredPrefix at hfiltered
    rw [sublist_self given n hn] at hfiltered
    exact hfiltered
  have hdecomp : filtered=result.filter keepNonA++tail := by
    rw [hfeq,hsplit,List.filter_append,htfilter]
  have hresultlen : Zlength (result.filter keepNonA)=suffix := by
    rw [hdecomp,Zlength_app,htlen] at hf
    omega
  have he : result.filter keepNonA=tail := by
    apply (ListLib.list_eq_ext _ _ 0).mpr
    refine ⟨by change Zlength (result.filter keepNonA)=Zlength tail;omega,?_⟩
    intro j hj
    change 0≤j ∧ j<Zlength (result.filter keepNonA) at hj
    have hm := hmatch j (by omega)
    rw [hdecomp] at hm
    have he : Znth j (result.filter keepNonA++tail) 0=Znth j (result.filter keepNonA) 0 := ListLib.app_Znth1 0 _ _ _ hj
    rw [he] at hm
    change Znth j (result.filter keepNonA) 0=Znth j (sublist pref n given) 0
    rw [Znth_sublist 0 pref j n given (by omega) (by omega),show j+pref=pref+j by omega]
    exact hm
  change given=result++result.filter keepNonA
  rw [he];exact hsplit

theorem even_land_one (z : Int) : Z.land (2*z) 1=0 := by rw [land_one_mod];omega

theorem written_prefix (given result : List Int) (pref : Int)
    (hp : 0≤pref ∧ pref≤Zlength given) (hr : pref=Zlength result) (hg : GeneratesHatedAString result given) :
    sublist 0 (Zlength result+1) (replace_Znth pref 0 (given++[0]))=result++[0] := by
  have hglen : Zlength (given++[0])=Zlength given+1 := by rw [Zlength_app,Zlength_cons,Zlength_nil];omega
  have hlen : Zlength (replace_Znth pref 0 (given++[0]))=Zlength given+1 := by rw [Zlength_replace_Znth,hglen]
  have hslen : Zlength (sublist 0 (Zlength result+1) (replace_Znth pref 0 (given++[0])))=Zlength result+1 := by
    exact ListLib.Zlength_sublist0 _ _ (by change 0≤Zlength result+1 ∧ Zlength result+1≤Zlength (replace_Znth pref 0 (given++[0]));omega)
  apply (ListLib.list_eq_ext _ _ 0).mpr
  refine ⟨?_,?_⟩
  · change Zlength (sublist 0 (Zlength result+1) (replace_Znth pref 0 (given++[0])))=Zlength (result++[0])
    rw [hslen,Zlength_app,Zlength_cons,Zlength_nil];omega
  · intro j hj
    change 0≤j ∧ j<Zlength (sublist 0 (Zlength result+1) (replace_Znth pref 0 (given++[0]))) at hj
    rw [hslen] at hj
    change Znth j (sublist 0 (Zlength result+1) (replace_Znth pref 0 (given++[0]))) 0=Znth j (result++[0]) 0
    have hjsub : Znth j (sublist 0 (Zlength result+1) (replace_Znth pref 0 (given++[0]))) 0=Znth j (replace_Znth pref 0 (given++[0])) 0 := ListLib.Znth_sublist0 0 j _ _ (by omega)
    rw [hjsub]
    by_cases he : j=pref
    · subst j
      rw [Znth_replace_Znth_Same 0 _ _ _ (by omega),hr,ListLib.app_Znth2 0 result [0] _ (by rfl)]
      change 0=Znth (Zlength result-Zlength result) [0] 0
      rw [Int.sub_self];rfl
    · rw [Znth_replace_Znth_Diff 0 _ pref j _ (by omega) (by omega) (by omega)]
      have h1 : Znth j (given++[0]) 0=Znth j given 0 := ListLib.app_Znth1 0 given [0] j (by change 0≤j ∧ j<Zlength given;omega)
      have h2 : Znth j (result++result.filter keepNonA) 0=Znth j result 0 := ListLib.app_Znth1 0 result (result.filter keepNonA) j (by change 0≤j ∧ j<Zlength result;omega)
      have h3 : Znth j (result++[0]) 0=Znth j result 0 := ListLib.app_Znth1 0 result [0] j (by change 0≤j ∧ j<Zlength result;omega)
      rw [h1,h3,hg,h2]

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib
