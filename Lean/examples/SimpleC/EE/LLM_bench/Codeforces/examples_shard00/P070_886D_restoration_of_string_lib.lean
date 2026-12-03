import SimpleC.SL.LeanPrinterPrelude
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import SumLib.ZRange
set_option maxHeartbeats 700000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def LowercaseLetter (c : Int) : Prop := 97 ≤ c ∧ c ≤ 122
def Pre (given : List (List Int)) : Prop :=
  (1 ≤ Zlength given ∧ Zlength given ≤ 100000) ∧
  List.Forall (fun word=>(0 < Zlength word ∧ Zlength word ≤ 100000) ∧ List.Forall LowercaseLetter word) given
def OccursContiguously (word text : List Int) : Prop := ∃ before after,text=before++word++after
def GoodRestoration (given : List (List Int)) (text : List Int) : Prop :=
  text.Nodup ∧ (∀ c,c ∈ text ↔ ∃ word,word ∈ given ∧ c ∈ word) ∧
  ∀ word,word ∈ given → OccursContiguously word text
def Spec (given : List (List Int)) (out : Option (List Int)) : Prop :=
  match out with
  | some text=>GoodRestoration given text
  | none=>∀ text,¬GoodRestoration given text
def BoundedGraphArray (values : List Int) : Prop :=
  Zlength values=26 ∧ ∀ k,0 ≤ k ∧ k < 26 → -1 ≤ Znth k values (-1) ∧ Znth k values (-1) < 26
def BooleanArray (values : List Int) : Prop :=
  Zlength values=26 ∧ ∀ k,0 ≤ k ∧ k < 26 → Znth k values 0=0 ∨ Znth k values 0=1
def AllMinusOne (values : List Int) : Prop := ∀ k,0 ≤ k ∧ k < Zlength values → Znth k values (-1)= -1
def AllZero (values : List Int) : Prop := ∀ k,0 ≤ k ∧ k < Zlength values → Znth k values 0=0
def UsedInWords (words : List (List Int)) (c : Int) : Prop := ∃ word,word ∈ words ∧ c ∈ word
def AdjacentInWords (words : List (List Int)) (left right : Int) : Prop :=
  ∃ word i,word ∈ words ∧ 0 ≤ i ∧ i+1 < Zlength word ∧ Znth i word 0=left ∧ Znth (i+1) word 0=right
def CompatibleWords (words : List (List Int)) : Prop :=
  (∀ word,word ∈ words → word.Nodup) ∧
  (∀ left right1 right2,AdjacentInWords words left right1 → AdjacentInWords words left right2 → right1=right2) ∧
  ∀ left1 left2 right,AdjacentInWords words left1 right → AdjacentInWords words left2 right → left1=left2
def EncodesGraph (words : List (List Int)) (next prev used : List Int) : Prop :=
  CompatibleWords words ∧ BoundedGraphArray next ∧ BoundedGraphArray prev ∧ BooleanArray used ∧
  (∀ c,0 ≤ c ∧ c < 26 → (Znth c used 0=1 ↔ UsedInWords words (97+c))) ∧
  (∀ left right,(0 ≤ left ∧ left < 26) → (0 ≤ right ∧ right < 26) →
    (Znth left next (-1)=right ↔ AdjacentInWords words (97+left) (97+right))) ∧
  ∀ left right,(0 ≤ left ∧ left < 26) → (0 ≤ right ∧ right < 26) →
    (Znth right prev (-1)=left ↔ AdjacentInWords words (97+left) (97+right))
def InitState (next_prefix prev_prefix used : List Int) : Prop :=
  Zlength next_prefix=Zlength prev_prefix ∧ AllMinusOne next_prefix ∧ AllMinusOne prev_prefix ∧ BooleanArray used ∧ AllZero used
def GraphBuildState (given : List (List Int)) (words_done : Int) (next prev used : List Int) : Prop :=
  Pre given ∧ EncodesGraph (sublist 0 words_done given) next prev used
def WordScanState (given : List (List Int)) (word_index scanned : Int) (next prev used seen : List Int) (last : Int) : Prop :=
  let word:=Znth word_index given []
  Pre given ∧ EncodesGraph (sublist 0 word_index given++[sublist 0 scanned word]) next prev used ∧ BooleanArray seen ∧
  (∀ c,0 ≤ c ∧ c < 26 → (Znth c seen 0=1 ↔ 97+c ∈ sublist 0 scanned word)) ∧
  ((scanned=0 ∧ last= -1) ∨ (0 < scanned ∧ last=Znth (scanned-1) word 0-97))
inductive NextReach (next : List Int) : Int → Int → Prop where
  | refl (c) : NextReach next c c
  | step {start mid finish} : Znth start next (-1)=mid → (0 ≤ mid ∧ mid < 26) →
      NextReach next mid finish → NextReach next start finish
def IsHead (prev used : List Int) (c : Int) : Prop :=
  (0 ≤ c ∧ c < 26) ∧ Znth c used 0=1 ∧ Znth c prev (-1)= -1
def CompletedHeadSet (next prev used : List Int) (heads_done : Int) (visited : List Int) : Prop :=
  BooleanArray visited ∧ ∀ c,0 ≤ c ∧ c < 26 →
    (Znth c visited 0=1 ↔ ∃ head,(0 ≤ head ∧ head < heads_done) ∧ IsHead prev used head ∧ NextReach next head c)
def OutputMatchesVisited (visited output : List Int) : Prop :=
  output.Nodup ∧ ∀ c,0 ≤ c ∧ c < 26 → (Znth c visited 0=1 ↔ 97+c ∈ output)
inductive PathPrefix (next : List Int) (start : Int) : List Int → Int → Prop where
  | start : PathPrefix next start [] start
  | step {path current successor} : PathPrefix next start path current → (0 ≤ current ∧ current < 26) →
      Znth current next (-1)=successor → PathPrefix next start (path++[current]) successor
def MarkedPath (before path after : List Int) : Prop :=
  BooleanArray before ∧ BooleanArray after ∧ ∀ c,0 ≤ c ∧ c < 26 →
    (Znth c after 0=1 ↔ Znth c before 0=1 ∨ c ∈ path)
inductive OrderedTraversal (next prev used : List Int) : Int → List Int → Prop where
  | zero : OrderedTraversal next prev used 0 []
  | skip {bound output} : OrderedTraversal next prev used bound output → (0 ≤ bound ∧ bound < 26) →
      ¬IsHead prev used bound → OrderedTraversal next prev used (bound+1) output
  | head {bound output path} : OrderedTraversal next prev used bound output → (0 ≤ bound ∧ bound < 26) →
      IsHead prev used bound → PathPrefix next bound path (-1) →
      OrderedTraversal next prev used (bound+1) (output++path.map (fun c=>97+c))
def TraversalState (next prev used : List Int) (heads_done : Int) (visited output : List Int) : Prop :=
  CompletedHeadSet next prev used heads_done visited ∧ OutputMatchesVisited visited output ∧ OrderedTraversal next prev used heads_done output
def PathScanState (next prev used : List Int) (start current : Int) (visited output : List Int) : Prop :=
  ∃ visited_before output_before path,TraversalState next prev used start visited_before output_before ∧ IsHead prev used start ∧
    PathPrefix next start path current ∧ MarkedPath visited_before path visited ∧ output=output_before++path.map (fun c=>97+c) ∧
    (current= -1 ∨ ((0 ≤ current ∧ current < 26) ∧ Znth current visited 0=0))
def CoverageScanState (used visited : List Int) (checked : Int) : Prop :=
  BooleanArray used ∧ BooleanArray visited ∧ ∀ c,0 ≤ c ∧ c < checked → Znth c used 0=1 → Znth c visited 0=1
def SuccessfulTraversal (given : List (List Int)) (next prev used visited output : List Int) : Prop :=
  EncodesGraph given next prev used ∧ TraversalState next prev used 26 visited output ∧ CoverageScanState used visited 26 ∧ GoodRestoration given output

theorem zero_state : BooleanArray (List.replicate 26 0) ∧ AllZero (List.replicate 26 0) := by
  exact ⟨⟨rfl,fun k _=>Or.inl (Znth_repeat 0 26 k)⟩,fun k _=>Znth_repeat 0 26 k⟩

theorem minus_one_snoc (xs : List Int) (h : AllMinusOne xs) : AllMinusOne (xs++[-1]) := by
  intro k hk
  rw[Zlength_app,Zlength_cons,Zlength_nil] at hk
  by_cases hb : k < Zlength xs
  · exact (ListLib.app_Znth1 (-1) xs [-1] k ⟨hk.1,hb⟩).trans (h k ⟨hk.1,hb⟩)
  · have he : k=Zlength xs := by omega
    rw[he,app_Znth2 (-1) xs [-1] _ (le_refl _),Int.sub_self,Znth0_cons]

theorem init_snoc (next prev used : List Int) (h : InitState next prev used) : InitState (next++[-1]) (prev++[-1]) used := by
  exact ⟨by rw[Zlength_app,Zlength_app,h.1],minus_one_snoc next h.2.1,minus_one_snoc prev h.2.2.1,h.2.2.2⟩

theorem empty_compatible : CompatibleWords [] := by
  refine ⟨fun _ h=>False.elim (List.not_mem_nil h),?_,?_⟩
  · intro a b c h;obtain ⟨w,i,hw,_⟩:=h;exact False.elim (List.not_mem_nil hw)
  · intro a b c h;obtain ⟨w,i,hw,_⟩:=h;exact False.elim (List.not_mem_nil hw)

theorem encodes_empty (next prev used : List Int) (hn : Zlength next=26) (hp : Zlength prev=26)
    (h : InitState next prev used) : EncodesGraph [] next prev used := by
  refine ⟨empty_compatible,⟨hn,?_⟩,⟨hp,?_⟩,h.2.2.2.1,?_,?_,?_⟩
  · intro k hk;rw[h.2.1 k (by rw[hn];exact hk)];omega
  · intro k hk;rw[h.2.2.1 k (by rw[hp];exact hk)];omega
  · intro c hc
    rw[h.2.2.2.2 c (by rw[h.2.2.2.1.1];exact hc)]
    constructor
    · intro hf;omega
    · rintro ⟨w,hw,_⟩;exact False.elim (List.not_mem_nil hw)
  · intro a b ha hb
    rw[h.2.1 a (by rw[hn];exact ha)]
    constructor
    · intro he;omega
    · rintro ⟨w,i,hw,_⟩;exact False.elim (List.not_mem_nil hw)
  · intro a b ha hb
    rw[h.2.2.1 b (by rw[hp];exact hb)]
    constructor
    · intro he;omega
    · rintro ⟨w,i,hw,_⟩;exact False.elim (List.not_mem_nil hw)

theorem used_snoc (words : List (List Int)) (word : List Int) (c : Int) :
    UsedInWords (words++[word]) c ↔ UsedInWords words c ∨ c ∈ word := by
  constructor
  · rintro ⟨w,hw,hc⟩
    rcases List.mem_append.mp hw with hw|hw
    · exact Or.inl ⟨w,hw,hc⟩
    · have he:=List.mem_singleton.mp hw;subst w;exact Or.inr hc
  · rintro (⟨w,hw,hc⟩|hc)
    · exact ⟨w,List.mem_append.mpr (Or.inl hw),hc⟩
    · exact ⟨word,List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),hc⟩

def Adjacent (word : List Int) (left right : Int) : Prop :=
  ∃ i,0 ≤ i ∧ i+1 < Zlength word ∧ Znth i word 0=left ∧ Znth (i+1) word 0=right

theorem adjacent_snoc (words : List (List Int)) (word : List Int) (a b : Int) :
    AdjacentInWords (words++[word]) a b ↔ AdjacentInWords words a b ∨ Adjacent word a b := by
  constructor
  · rintro ⟨w,i,hw,hi⟩
    rcases List.mem_append.mp hw with hw|hw
    · exact Or.inl ⟨w,i,hw,hi⟩
    · have he:=List.mem_singleton.mp hw;subst w;exact Or.inr ⟨i,hi⟩
  · rintro (⟨w,i,hw,hi⟩|⟨i,hi⟩)
    · exact ⟨w,i,List.mem_append.mpr (Or.inl hw),hi⟩
    · exact ⟨word,i,List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),hi⟩

theorem adjacent_empty (a b : Int) : ¬Adjacent [] a b := by
  rintro ⟨i,hi,hb,_⟩
  rw[Zlength_nil] at hb
  omega

theorem encodes_append_empty (words : List (List Int)) (next prev used : List Int) (h : EncodesGraph words next prev used) :
    EncodesGraph (words++[[]]) next prev used := by
  have hu : ∀ c,UsedInWords (words++[[]]) c ↔ UsedInWords words c := by
    intro c;rw[used_snoc];simp only[List.not_mem_nil,or_false]
  have ha : ∀ a b,AdjacentInWords (words++[[]]) a b ↔ AdjacentInWords words a b := by
    intro a b;rw[adjacent_snoc];simp only[adjacent_empty,or_false]
  refine ⟨⟨?_,?_,?_⟩,h.2.1,h.2.2.1,h.2.2.2.1,?_,?_,?_⟩
  · intro word hw
    rcases List.mem_append.mp hw with hw|hw
    · exact h.1.1 word hw
    · have he:=List.mem_singleton.mp hw;subst word;exact List.nodup_nil
  · intro a b c hab hac;exact h.1.2.1 a b c ((ha a b).mp hab) ((ha a c).mp hac)
  · intro a b c hac hbc;exact h.1.2.2 a b c ((ha a c).mp hac) ((ha b c).mp hbc)
  · intro c hc;rw[hu];exact h.2.2.2.2.1 c hc
  · intro a b hab hac;rw[ha];exact h.2.2.2.2.2.1 a b hab hac
  · intro a b hab hac;rw[ha];exact h.2.2.2.2.2.2 a b hab hac

theorem word_initial (given : List (List Int)) (z : Int) (next prev used : List Int) (h : GraphBuildState given z next prev used) :
    WordScanState given z 0 next prev used (List.replicate 26 0) (-1) := by
  unfold WordScanState
  dsimp only
  rw[Zsublist_nil (Znth z given []) 0 0 (by omega)]
  refine ⟨h.1,encodes_append_empty _ next prev used h.2,zero_state.1,?_,Or.inl ⟨rfl,rfl⟩⟩
  intro c hc
  rw[Znth_repeat]
  simp only[List.not_mem_nil]
  decide

theorem used_extend (base : List (List Int)) (pfx : List Int) (ch c : Int) :
    UsedInWords (base++[pfx++[ch]]) c ↔ UsedInWords (base++[pfx]) c ∨ c=ch := by
  rw[used_snoc,used_snoc,List.mem_append,List.mem_singleton,or_assoc]

theorem boolean_update (xs : List Int) (i v : Int) (h : BooleanArray xs) (hi : 0 ≤ i ∧ i < 26) (hv : v=0 ∨ v=1) :
    BooleanArray (replace_Znth i v xs) := by
  refine ⟨by rw[Zlength_replace_Znth];exact h.1,?_⟩
  intro k hk
  by_cases he : i=k
  · subst i;rw[Znth_replace_Znth_Same 0 xs k v (by rw[h.1];exact hk)];exact hv
  · rw[Znth_replace_Znth_Diff 0 xs i k v (by rw[h.1];exact hi) (by rw[h.1];exact hk) he];exact h.2 k hk

theorem nth_app_left (xs ys : List Int) (i d : Int) (hi : 0 ≤ i ∧ i < Zlength xs) :
    Znth i (xs++ys) d=Znth i xs d := ListLib.app_Znth1 d xs ys i hi

theorem nth_snoc_last (xs : List Int) (ch d : Int) : Znth (Zlength xs) (xs++[ch]) d=ch := by
  rw[app_Znth2 d xs [ch] _ (le_refl _),Int.sub_self,Znth0_cons]

theorem adjacent_append_char (pfx : List Int) (ch tail a b : Int) (hp : 0 < Zlength pfx)
    (ht : Znth (Zlength pfx-1) pfx 0=tail) :
    Adjacent (pfx++[ch]) a b ↔ Adjacent pfx a b ∨ (a=tail ∧ b=ch) := by
  constructor
  · rintro ⟨i,hi,hib,hleft,hright⟩
    rw[Zlength_app,Zlength_cons,Zlength_nil] at hib
    by_cases hlast : i+1 < Zlength pfx
    · rw[nth_app_left pfx [ch] i 0 (by omega)] at hleft
      rw[nth_app_left pfx [ch] (i+1) 0 (by omega)] at hright
      exact Or.inl ⟨i,hi,hlast,hleft,hright⟩
    · have he : i+1=Zlength pfx := by omega
      have hi' : i=Zlength pfx-1 := by omega
      rw[nth_app_left pfx [ch] i 0 (by omega),hi',ht] at hleft
      rw[he,nth_snoc_last] at hright
      exact Or.inr ⟨hleft.symm,hright.symm⟩
  · rintro (⟨i,hi,hib,hleft,hright⟩|⟨ha,hb⟩)
    · exact ⟨i,hi,by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,
        (nth_app_left pfx [ch] i 0 (by omega)).trans hleft,
        (nth_app_left pfx [ch] (i+1) 0 (by omega)).trans hright⟩
    · rw[ha,hb]
      refine ⟨Zlength pfx-1,by omega,by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,?_,?_⟩
      · rw[nth_app_left pfx [ch] (Zlength pfx-1) 0 (by omega)];exact ht
      · rw[Int.sub_add_cancel,nth_snoc_last]

theorem adjacent_extend (base : List (List Int)) (pfx : List Int) (ch tail a b : Int) (hp : 0 < Zlength pfx)
    (ht : Znth (Zlength pfx-1) pfx 0=tail) :
    AdjacentInWords (base++[pfx++[ch]]) a b ↔ AdjacentInWords (base++[pfx]) a b ∨ (a=tail ∧ b=ch) := by
  rw[adjacent_snoc,adjacent_snoc,adjacent_append_char pfx ch tail a b hp ht,or_assoc]

theorem adjacent_singleton (base : List (List Int)) (ch a b : Int) :
    AdjacentInWords (base++[[ch]]) a b ↔ AdjacentInWords base a b := by
  rw[adjacent_snoc]
  have hn : ¬Adjacent [ch] a b := by
    rintro ⟨i,hi,hb,_⟩
    rw[Zlength_cons,Zlength_nil] at hb
    omega
  exact or_iff_left hn

theorem adjacent_used (words : List (List Int)) (a b : Int) (h : AdjacentInWords words a b) :
    UsedInWords words a ∧ UsedInWords words b := by
  obtain ⟨w,i,hw,hi,hb,ha,hr⟩:=h
  exact ⟨⟨w,hw,ha ▸ SumLib.Znth_In_Zlength w 0 i (by omega)⟩,
    ⟨w,hw,hr ▸ SumLib.Znth_In_Zlength w 0 (i+1) (by omega)⟩⟩

theorem nodup_snoc (pfx : List Int) (ch : Int) (hp : pfx.Nodup) (hc : ch ∉ pfx) : (pfx++[ch]).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hp,List.nodup_singleton ch,?_⟩
  intro x hx y hy he
  have hey:=List.mem_singleton.mp hy
  exact hc ((he.trans hey) ▸ hx)

theorem encodes_congr (old new : List (List Int)) (next prev used : List Int) (h : EncodesGraph old next prev used)
    (hn : ∀ w,w ∈ new → w.Nodup) (hu : ∀ c,UsedInWords new c ↔ UsedInWords old c)
    (ha : ∀ a b,AdjacentInWords new a b ↔ AdjacentInWords old a b) : EncodesGraph new next prev used := by
  refine ⟨⟨hn,?_,?_⟩,h.2.1,h.2.2.1,h.2.2.2.1,?_,?_,?_⟩
  · intro a b c hab hac;exact h.1.2.1 a b c ((ha a b).mp hab) ((ha a c).mp hac)
  · intro a b c hac hbc;exact h.1.2.2 a b c ((ha a c).mp hac) ((ha b c).mp hbc)
  · intro c hc;rw[hu];exact h.2.2.2.2.1 c hc
  · intro a b hab hac;rw[ha];exact h.2.2.2.2.2.1 a b hab hac
  · intro a b hab hac;rw[ha];exact h.2.2.2.2.2.2 a b hab hac

theorem encodes_existing (base : List (List Int)) (pfx : List Int) (ch tail : Int) (next prev used : List Int)
    (hp : 0 < Zlength pfx) (ht : Znth (Zlength pfx-1) pfx 0=tail) (he : EncodesGraph (base++[pfx]) next prev used)
    (hedge : AdjacentInWords (base++[pfx]) tail ch) (hfresh : ch ∉ pfx) :
    EncodesGraph (base++[pfx++[ch]]) next prev used := by
  apply encodes_congr (base++[pfx]) _ next prev used he
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact he.1.1 w (List.mem_append.mpr (Or.inl hw))
    · have hw':=List.mem_singleton.mp hw
      rw[hw']
      exact nodup_snoc pfx ch (he.1.1 pfx (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))) hfresh
  · intro c
    rw[used_extend]
    constructor
    · rintro (h|heq)
      · exact h
      · rw[heq];exact (adjacent_used _ tail ch hedge).2
    · exact Or.inl
  · intro a b
    rw[adjacent_extend base pfx ch tail a b hp ht]
    constructor
    · rintro (h|⟨rfl,rfl⟩)
      · exact h
      · exact hedge
    · exact Or.inl

theorem bounded_update (xs : List Int) (i v : Int) (h : BoundedGraphArray xs)
    (hi : 0 ≤ i ∧ i < 26) (hv : -1 ≤ v ∧ v < 26) : BoundedGraphArray (replace_Znth i v xs) := by
  refine ⟨by rw[Zlength_replace_Znth];exact h.1,?_⟩
  intro k hk
  by_cases he : i=k
  · subst i;rw[Znth_replace_Znth_Same (-1) xs k v (by rw[h.1];exact hk)];exact hv
  · rw[Znth_replace_Znth_Diff (-1) xs i k v (by rw[h.1];exact hi) (by rw[h.1];exact hk) he];exact h.2 k hk

theorem one_update_iff (xs : List Int) (i k : Int) (hl : Zlength xs=26)
    (hi : 0 ≤ i ∧ i < 26) (hk : 0 ≤ k ∧ k < 26) :
    Znth k (replace_Znth i 1 xs) 0=1 ↔ Znth k xs 0=1 ∨ k=i := by
  by_cases he : i=k
  · subst i;rw[Znth_replace_Znth_Same 0 xs k 1 (by rw[hl];exact hk)];simp only[or_true]
  · rw[Znth_replace_Znth_Diff 0 xs i k 1 (by rw[hl];exact hi) (by rw[hl];exact hk) he]
    simp only[Ne.symm he,or_false]

theorem encodes_first (base : List (List Int)) (ch : Int) (next prev used : List Int)
    (he : EncodesGraph base next prev used) (hc : 97 ≤ ch ∧ ch ≤ 122) :
    EncodesGraph (base++[[ch]]) next prev (replace_Znth (ch-97) 1 used) := by
  have hb : 0 ≤ ch-97 ∧ ch-97 < 26 := by omega
  refine ⟨⟨?_,?_,?_⟩,he.2.1,he.2.2.1,boolean_update used (ch-97) 1 he.2.2.2.1 hb (Or.inr rfl),?_,?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact he.1.1 w hw
    · have hw':=List.mem_singleton.mp hw;rw[hw'];exact List.nodup_singleton ch
  · intro a b c hab hac
    exact he.1.2.1 a b c ((adjacent_singleton base ch a b).mp hab) ((adjacent_singleton base ch a c).mp hac)
  · intro a b c hac hbc
    exact he.1.2.2 a b c ((adjacent_singleton base ch a c).mp hac) ((adjacent_singleton base ch b c).mp hbc)
  · intro c hc
    rw[one_update_iff used (ch-97) c he.2.2.2.1.1 hb hc,he.2.2.2.2.1 c hc,used_snoc,List.mem_singleton]
    exact or_congr_right (by omega)
  · intro a b ha hb;rw[adjacent_singleton];exact he.2.2.2.2.2.1 a b ha hb
  · intro a b ha hb;rw[adjacent_singleton];exact he.2.2.2.2.2.2 a b ha hb

theorem encodes_new (base : List (List Int)) (pfx next prev used : List Int) (last x : Int)
    (hp : 0 < Zlength pfx) (ht : Znth (Zlength pfx-1) pfx 0=97+last)
    (hl : 0 ≤ last ∧ last < 26) (hx : 0 ≤ x ∧ x < 26)
    (he : EncodesGraph (base++[pfx]) next prev used)
    (hn : Znth last next (-1)= -1) (hv : Znth x prev (-1)= -1) (hf : 97+x ∉ pfx)
    (hlo : ∀ c,UsedInWords (base++[pfx]) c → 97 ≤ c ∧ c ≤ 122) :
    EncodesGraph (base++[pfx++[97+x]]) (replace_Znth last x next) (replace_Znth x last prev) (replace_Znth x 1 used) := by
  have noout : ∀ r,¬AdjacentInWords (base++[pfx]) (97+last) r := by
    intro r hr
    have hb:=hlo r (adjacent_used _ _ _ hr).2
    have hh:= (he.2.2.2.2.2.1 last (r-97) hl (by omega)).mpr (by rw[show 97+(r-97)=r by omega];exact hr)
    omega
  have noin : ∀ l,¬AdjacentInWords (base++[pfx]) l (97+x) := by
    intro l hh
    have hb:=hlo l (adjacent_used _ _ _ hh).1
    have hv':= (he.2.2.2.2.2.2 (l-97) x (by omega) hx).mpr (by rw[show 97+(l-97)=l by omega];exact hh)
    omega
  have hadj:=adjacent_extend base pfx (97+x) (97+last)
  refine ⟨⟨?_,?_,?_⟩,bounded_update next last x he.2.1 hl (by omega),
    bounded_update prev x last he.2.2.1 hx (by omega),boolean_update used x 1 he.2.2.2.1 hx (Or.inr rfl),?_,?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact he.1.1 w (List.mem_append.mpr (Or.inl hw))
    · rw[List.mem_singleton.mp hw]
      exact nodup_snoc pfx (97+x) (he.1.1 pfx (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))) hf
  · intro l r s hr hs
    rcases (hadj l r hp ht).mp hr with hr|⟨hlr,hrr⟩ <;>
      rcases (hadj l s hp ht).mp hs with hs|⟨hls,hss⟩
    · exact he.1.2.1 l r s hr hs
    · exact False.elim (noout r (hls ▸ hr))
    · exact False.elim (noout s (hlr ▸ hs))
    · exact hrr.trans hss.symm
  · intro l m r hl' hm
    rcases (hadj l r hp ht).mp hl' with hl'|⟨hll,hlr⟩ <;>
      rcases (hadj m r hp ht).mp hm with hm|⟨hmm,hmr⟩
    · exact he.1.2.2 l m r hl' hm
    · exact False.elim (noin l (hmr ▸ hl'))
    · exact False.elim (noin m (hlr ▸ hm))
    · exact hll.trans hmm.symm
  · intro c hc
    rw[one_update_iff used x c he.2.2.2.1.1 hx hc,he.2.2.2.2.1 c hc,used_extend]
    exact or_congr_right (by omega)
  · intro l r hl' hr
    rw[hadj (97+l) (97+r) hp ht]
    by_cases heq : last=l
    · subst l
      rw[Znth_replace_Znth_Same (-1) next last x (by rw[he.2.1.1];exact hl)]
      have hnold:=noout (97+r)
      simp only[hnold,false_or,true_and]
      omega
    · rw[Znth_replace_Znth_Diff (-1) next last l x (by rw[he.2.1.1];exact hl)
        (by rw[he.2.1.1];exact hl') heq,he.2.2.2.2.2.1 l r hl' hr]
      have hneq : 97+l ≠ 97+last := by omega
      simp only[hneq,false_and,or_false]
  · intro l r hl' hr
    rw[hadj (97+l) (97+r) hp ht]
    by_cases heq : x=r
    · subst r
      rw[Znth_replace_Znth_Same (-1) prev x last (by rw[he.2.2.1.1];exact hx)]
      have hnold:=noin (97+l)
      simp only[hnold,false_or,and_true]
      omega
    · rw[Znth_replace_Znth_Diff (-1) prev x r last (by rw[he.2.2.1.1];exact hx)
        (by rw[he.2.2.1.1];exact hr) heq,he.2.2.2.2.2.2 l r hl' hr]
      have hneq : 97+r ≠ 97+x := by omega
      simp only[hneq,and_false,or_false]

theorem prefix_step (word : List Int) (i : Int) (hi : 0 ≤ i ∧ i < Zlength word) :
    sublist 0 (i+1) word=sublist 0 i word++[Znth i word 0] := by
  rw[sublist_split 0 (i+1) i word (by omega) (by omega),sublist_single 0 i word hi]

theorem sublist_member {A : Type} (xs : List A) (lo hi : Int) (x : A) (hx : x ∈ sublist lo hi xs) : x ∈ xs :=
  List.mem_of_mem_take (List.mem_of_mem_drop hx)

theorem forall_mem {A : Type} {P : A → Prop} {xs : List A} (h : List.Forall P xs) (x : A) (hx : x ∈ xs) : P x :=
  Unifysl.coq_list_forall_iff_forall_mem.mp h x hx

theorem scanned_letters (given : List (List Int)) (z i : Int) (hz : 0 ≤ z ∧ z < Zlength given)
    (hp : Pre given) : ∀ c,UsedInWords (sublist 0 z given++[sublist 0 i (Znth z given [])]) c → LowercaseLetter c := by
  intro c ⟨w,hw,hc⟩
  rcases List.mem_append.mp hw with hw|hw
  · exact forall_mem (forall_mem hp.2 w (sublist_member given 0 z w hw)).2 c hc
  · rw[List.mem_singleton.mp hw] at hc
    exact forall_mem (forall_mem hp.2 _ (SumLib.Znth_In_Zlength given [] z hz)).2 c (sublist_member _ 0 i c hc)

theorem word_step_common (given : List (List Int)) (z i last x : Int) (next prev used seen next' prev' used' : List Int)
    (hi : 0 ≤ i ∧ i < Zlength (Znth z given [])) (hx : 0 ≤ x ∧ x < 26)
    (hs : WordScanState given z i next prev used seen last) (hc : Znth i (Znth z given []) 0=97+x)
    (he : EncodesGraph (sublist 0 z given++[sublist 0 i (Znth z given [])++[97+x]]) next' prev' used') :
    WordScanState given z (i+1) next' prev' used' (replace_Znth x 1 seen) x := by
  have hp:=prefix_step (Znth z given []) i hi
  rw[hc] at hp
  refine ⟨hs.1,?_,boolean_update seen x 1 hs.2.2.1 hx (Or.inr rfl),?_,Or.inr ⟨by omega,?_⟩⟩
  · rw[hp];exact he
  · intro c hc'
    rw[one_update_iff seen x c hs.2.2.1.1 hx hc',hs.2.2.2.1 c hc',hp,List.mem_append,List.mem_singleton]
    exact or_congr_right (by omega)
  · rw[show i+1-1=i by omega,hc];omega

theorem word_tail (given : List (List Int)) (z i : Int) (next prev used seen : List Int) (last : Int)
    (hi : 0 ≤ i ∧ i < Zlength (Znth z given [])) (hl : 0 ≤ last)
    (hs : WordScanState given z i next prev used seen last) :
    0 < Zlength (sublist 0 i (Znth z given [])) ∧
    Znth (Zlength (sublist 0 i (Znth z given []))-1) (sublist 0 i (Znth z given [])) 0=97+last := by
  have hlen : Zlength (sublist 0 i (Znth z given []))=i :=
    ListLib.Zlength_sublist0 i (Znth z given []) ⟨hi.1,le_of_lt hi.2⟩
  rcases hs.2.2.2.2 with ⟨hz,hm⟩|⟨hip,hlast⟩
  · omega
  · rw[hlen]
    refine ⟨hip,?_⟩
    have he : Znth (i-1) (sublist 0 i (Znth z given [])) 0=Znth (i-1) (Znth z given []) 0 :=
      ListLib.Znth_sublist0 0 (i-1) i (Znth z given []) (by omega)
    rw[he]
    omega

theorem word_step_existing (given : List (List Int)) (z i last x : Int) (next prev used seen : List Int)
    (hi : 0 ≤ i ∧ i < Zlength (Znth z given [])) (hl : 0 ≤ last ∧ last < 26) (hx : 0 ≤ x ∧ x < 26)
    (hs : WordScanState given z i next prev used seen last) (hc : Znth i (Znth z given []) 0=97+x)
    (hn : Znth last next (-1)=x) (hv : Znth x seen 0=0) :
    WordScanState given z (i+1) next prev used (replace_Znth x 1 seen) x := by
  apply word_step_common given z i last x next prev used seen next prev used hi hx hs hc
  have ht:=word_tail given z i next prev used seen last hi hl.1 hs
  apply encodes_existing _ _ (97+x) (97+last) next prev used ht.1 ht.2 hs.2.1
  · exact (hs.2.1.2.2.2.2.2.1 last x hl hx).mp hn
  · intro hh
    have hh':=(hs.2.2.2.1 x hx).mpr hh
    omega

theorem word_step_new (given : List (List Int)) (z i last x : Int) (next prev used seen : List Int)
    (hz : 0 ≤ z ∧ z < Zlength given) (hi : 0 ≤ i ∧ i < Zlength (Znth z given []))
    (hl : 0 ≤ last ∧ last < 26) (hx : 0 ≤ x ∧ x < 26)
    (hs : WordScanState given z i next prev used seen last) (hc : Znth i (Znth z given []) 0=97+x)
    (hn : Znth last next (-1)= -1) (hv : Znth x prev (-1)= -1) (hseen : Znth x seen 0=0) :
    WordScanState given z (i+1) (replace_Znth last x next) (replace_Znth x last prev)
      (replace_Znth x 1 used) (replace_Znth x 1 seen) x := by
  apply word_step_common given z i last x next prev used seen _ _ _ hi hx hs hc
  have ht:=word_tail given z i next prev used seen last hi hl.1 hs
  apply encodes_new _ _ next prev used last x ht.1 ht.2 hl hx hs.2.1 hn hv
  · intro hh
    have hh':=(hs.2.2.2.1 x hx).mpr hh
    omega
  · exact scanned_letters given z i hz hs.1

theorem encodes_drop_empty (base : List (List Int)) (next prev used : List Int)
    (h : EncodesGraph (base++[[]]) next prev used) : EncodesGraph base next prev used := by
  apply encodes_congr _ base next prev used h
  · intro w hw;exact h.1.1 w (List.mem_append.mpr (Or.inl hw))
  · intro c;rw[used_snoc];simp only[List.not_mem_nil,or_false]
  · intro a b;rw[adjacent_snoc];simp only[adjacent_empty,or_false]

theorem word_step_first (given : List (List Int)) (z i last x : Int) (next prev used seen : List Int)
    (hz : 0 ≤ z ∧ z < Zlength given) (hi : 0 ≤ i ∧ i < Zlength (Znth z given [])) (hx : 0 ≤ x ∧ x < 26)
    (hs : WordScanState given z i next prev used seen last) (hc : Znth i (Znth z given []) 0=97+x)
    (hl : last < 0) :
    WordScanState given z (i+1) next prev (replace_Znth x 1 used) (replace_Znth x 1 seen) x := by
  have hizero : i=0 := by
    rcases hs.2.2.2.2 with ⟨hz,_⟩|⟨hip,hlast⟩
    · exact hz
    · have hm:=SumLib.Znth_In_Zlength (Znth z given []) 0 (i-1) (by omega)
      have hword:=SumLib.Znth_In_Zlength given [] z hz
      have hb:=forall_mem (forall_mem hs.1.2 _ hword).2 _ hm
      unfold LowercaseLetter at hb
      omega
  apply word_step_common given z i last x next prev used seen next prev _ hi hx hs hc
  have he:=hs.2.1
  rw[hizero,Zsublist_nil _ 0 0 (by omega)] at he ⊢
  simp only[List.nil_append]
  have h:=encodes_first (sublist 0 z given) (97+x) next prev used (encodes_drop_empty _ next prev used he) (by omega)
  rw[show 97+x-97=x by omega] at h
  exact h

theorem word_finish (given : List (List Int)) (z i last : Int) (next prev used seen : List Int)
    (hz : 0 ≤ z ∧ z < Zlength given) (hi : 0 ≤ i ∧ i ≤ Zlength (Znth z given []))
    (hs : WordScanState given z i next prev used seen last) (hc : Znth i (Znth z given []++[0]) 0=0) :
    GraphBuildState given (z+1) next prev used := by
  have hiend : i=Zlength (Znth z given []) := by
    by_contra hn
    have hib : i < Zlength (Znth z given []) := by omega
    rw[nth_app_left _ [0] i 0 ⟨hi.1,hib⟩] at hc
    have hword:=forall_mem hs.1.2 _ (SumLib.Znth_In_Zlength given [] z hz)
    have hchar:=forall_mem hword.2 _ (SumLib.Znth_In_Zlength _ 0 i ⟨hi.1,hib⟩)
    unfold LowercaseLetter at hchar
    omega
  refine ⟨hs.1,?_⟩
  rw[sublist_split 0 (z+1) z given (by omega) (by omega),sublist_single [] z given hz]
  have he:=hs.2.1
  rw[hiend,sublist_self (Znth z given []) _ rfl] at he
  exact he

theorem encoded_next_prev (words : List (List Int)) (next prev used : List Int) (a b : Int)
    (he : EncodesGraph words next prev used) (ha : 0 ≤ a ∧ a < 26) (hb : 0 ≤ b ∧ b < 26)
    (hedge : Znth a next (-1)=b) : Znth b prev (-1)=a :=
  (he.2.2.2.2.2.2 a b ha hb).mpr ((he.2.2.2.2.2.1 a b ha hb).mp hedge)

theorem reach_valid (next : List Int) (a b : Int) (hr : NextReach next a b) (ha : 0 ≤ a ∧ a < 26) : 0 ≤ b ∧ b < 26 := by
  induction hr with
  | refl => exact ha
  | step he hm hr ih => exact ih hm

theorem reach_last (next : List Int) (a b : Int) (hr : NextReach next a b) (ha : 0 ≤ a ∧ a < 26) :
    a=b ∨ ∃ pred,NextReach next a pred ∧ (0 ≤ pred ∧ pred < 26) ∧ (0 ≤ b ∧ b < 26) ∧ Znth pred next (-1)=b := by
  induction hr with
  | refl => exact Or.inl rfl
  | @step a mid b he hm hr ih =>
    rcases ih hm with heq|⟨pred,hp,hpb,hbb,hpe⟩
    · exact Or.inr ⟨a,.refl a,ha,heq ▸ hm,he.trans heq⟩
    · exact Or.inr ⟨pred,.step he hm hp,hpb,hbb,hpe⟩

theorem traversal_zero (next prev used visited : List Int) (hb : BooleanArray visited) (hz : AllZero visited) :
    TraversalState next prev used 0 visited [] := by
  refine ⟨⟨hb,?_⟩,⟨List.nodup_nil,?_⟩,.zero⟩
  · intro c hc
    rw[hz c (by rw[hb.1];exact hc)]
    constructor
    · intro hf;omega
    · rintro ⟨head,hh,_⟩;omega
  · intro c hc
    rw[hz c (by rw[hb.1];exact hc)]
    simp only[List.not_mem_nil];decide

theorem path_member_bounds (next path : List Int) (start current x : Int)
    (hp : PathPrefix next start path current) (hx : x ∈ path) : 0 ≤ x ∧ x < 26 := by
  induction hp with
  | start => exact False.elim (List.not_mem_nil hx)
  | @step path current successor hp hc he ih =>
    rcases List.mem_append.mp hx with hx|hx
    · exact ih hx
    · exact (List.mem_singleton.mp hx) ▸ hc

theorem path_member_prefix (next path : List Int) (start current x : Int)
    (hp : PathPrefix next start path current) (hx : x ∈ path) :
    ∃ before after,path=before++x::after ∧ PathPrefix next start before x := by
  induction hp with
  | start => exact False.elim (List.not_mem_nil hx)
  | @step path current successor hp hc he ih =>
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨before,after,heq,hp'⟩:=ih hx
      exact ⟨before,after++[current],by rw[heq,List.append_assoc];rfl,hp'⟩
    · have heq:=List.mem_singleton.mp hx
      exact ⟨path,[],by rw[heq],heq.symm ▸ hp⟩

theorem head_reaching_current (words : List (List Int)) (next prev used path : List Int) (start current head : Int)
    (he : EncodesGraph words next prev used) (hs : IsHead prev used start) (hh : IsHead prev used head)
    (hp : PathPrefix next start path current) (hr : NextReach next head current) : head=start := by
  induction hp with
  | start =>
    rcases reach_last next head start hr hh.1 with heq|⟨pred,_,hb,ht,hedge⟩
    · exact heq
    · have hv:=encoded_next_prev words next prev used pred start he hb ht hedge
      have hm:=hs.2.2
      omega
  | @step path current successor hp hc hedge ih =>
    have hsucc:=reach_valid next head successor hr hh.1
    have hv:=encoded_next_prev words next prev used current successor he hc hsucc hedge
    rcases reach_last next head successor hr hh.1 with heq|⟨pred,hrp,hb,_,hedgep⟩
    · have hm:=hh.2.2
      rw[heq] at hm
      omega
    · have hv':=encoded_next_prev words next prev used pred successor he hb hsucc hedgep
      have heq : pred=current := by omega
      exact ih (heq ▸ hrp)

theorem path_last (next path : List Int) (start current : Int) (hp : PathPrefix next start path current) :
    (path=[] ∧ current=start) ∨ ∃ before pred,path=before++[pred] ∧ PathPrefix next start before pred ∧
      (0 ≤ pred ∧ pred < 26) ∧ Znth pred next (-1)=current := by
  cases hp with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | @step path current successor hp hc he => exact Or.inr ⟨path,current,rfl,hp,hc,he⟩

theorem path_nodup (words : List (List Int)) (next prev used path : List Int) (start current : Int)
    (he : EncodesGraph words next prev used) (hs : IsHead prev used start)
    (hp : PathPrefix next start path current) : path.Nodup ∧ current ∉ path := by
  induction hp with
  | start => exact ⟨List.nodup_nil,List.not_mem_nil⟩
  | @step path current successor hp hc hedge ih =>
    refine ⟨nodup_snoc path current ih.1 ih.2,?_⟩
    intro hin
    have hsucc:=path_member_bounds next (path++[current]) start successor successor (.step hp hc hedge) hin
    have hv:=encoded_next_prev words next prev used current successor he hc hsucc hedge
    have hpre : ∃ before after,path++[current]=before++successor::after ∧ PathPrefix next start before successor :=
      path_member_prefix next (path++[current]) start successor successor (.step hp hc hedge) hin
    obtain ⟨before,after,heq,hpb⟩:=hpre
    rcases path_last next before start successor hpb with ⟨hbnil,hstart⟩|⟨p,pred,hbp,hpp,hpred,hpe⟩
    · have hm:=hs.2.2
      rw[hstart] at hv
      omega
    · have hv':=encoded_next_prev words next prev used pred successor he hpred hsucc hpe
      have hpc : pred=current := by omega
      have hbefore : current ∈ before := by rw[hbp,← hpc];exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      -- The predecessor occurs before the final current, contradicting nodup of the extended path.
      have hnd:=nodup_snoc path current ih.1 ih.2
      rw[heq] at hnd
      have hbeforelen : before.length ≤ path.length := by
        have hlen:=congrArg List.length heq
        simp only[List.length_append,List.length_cons,List.length_nil] at hlen
        omega
      have htake : before=path.take before.length := by
        have ht:=congrArg (List.take before.length) heq
        rw[List.take_append_of_le_length hbeforelen] at ht
        simpa only[List.take_append_of_le_length (le_refl _),List.take_length] using ht.symm
      exact ih.2 (List.mem_of_mem_take (htake ▸ hbefore))

theorem marked_extend (before path after : List Int) (c : Int) (hm : MarkedPath before path after) (hc : 0 ≤ c ∧ c < 26) :
    MarkedPath before (path++[c]) (replace_Znth c 1 after) := by
  refine ⟨hm.1,boolean_update after c 1 hm.2.1 hc (Or.inr rfl),?_⟩
  intro k hk
  rw[one_update_iff after c k hm.2.1.1 hc hk,hm.2.2 k hk,List.mem_append,List.mem_singleton,or_assoc]

theorem path_current_unvisited (words : List (List Int)) (next prev used path visited output : List Int) (start current : Int)
    (he : EncodesGraph words next prev used) (ht : TraversalState next prev used start visited output)
    (hh : IsHead prev used start) (hp : PathPrefix next start path current) (hc : 0 ≤ current ∧ current < 26) :
    Znth current visited 0=0 := by
  rcases ht.1.1.2 current hc with hzero|hone
  · exact hzero
  · obtain ⟨head,hhead,hh',hr⟩:=(ht.1.2 current hc).mp hone
    have heq:=head_reaching_current words next prev used path start current head he hh hh' hp hr
    omega

theorem path_start (words : List (List Int)) (next prev used visited output : List Int) (start : Int)
    (he : EncodesGraph words next prev used) (ht : TraversalState next prev used start visited output)
    (hb : 0 ≤ start ∧ start < 26) (hu : Znth start used 0 ≠ 0) (hp : Znth start prev 0 < 0) :
    PathScanState next prev used start start visited output := by
  have hd:=Znth_indep prev start (-1) 0 (by rw[he.2.2.1.1];exact hb)
  have hv:=he.2.2.1.2 start hb
  have hu' : Znth start used 0=1 := (he.2.2.2.1.2 start hb).resolve_left hu
  have hh : IsHead prev used start := ⟨hb,hu',by omega⟩
  refine ⟨visited,output,[],ht,hh,.start,⟨ht.1.1,ht.1.1,?_⟩,by simp only[List.map_nil,List.append_nil],Or.inr ⟨hb,?_⟩⟩
  · intro c hc;simp only[List.not_mem_nil,or_false]
  · exact path_current_unvisited words next prev used [] visited output start start he ht hh .start hb

theorem path_extend (words : List (List Int)) (next prev used visited output : List Int) (start current : Int)
    (he : EncodesGraph words next prev used) (hs : PathScanState next prev used start current visited output)
    (hc : 0 ≤ current ∧ current < 26) :
    PathScanState next prev used start (Znth current next 0) (replace_Znth current 1 visited) (output++[97+current]) := by
  obtain ⟨vb,ob,path,ht,hh,hp,hm,hout,_⟩:=hs
  have hd:=Znth_indep next current (-1) 0 (by rw[he.2.1.1];exact hc)
  have hp' : PathPrefix next start (path++[current]) (Znth current next 0) := .step hp hc hd
  have hm':=marked_extend vb path visited current hm hc
  refine ⟨vb,ob,path++[current],ht,hh,hp',hm',?_,?_⟩
  · rw[hout,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  · have hb:=he.2.1.2 current hc
    by_cases hz : Znth current next 0= -1
    · exact Or.inl hz
    · have hsucc : 0 ≤ Znth current next 0 ∧ Znth current next 0 < 26 := by omega
      refine Or.inr ⟨hsucc,?_⟩
      have hv:=path_current_unvisited words next prev used _ vb ob start _ he ht hh hp' hsucc
      have hn:=(path_nodup words next prev used _ start _ he hh hp').2
      rcases hm'.2.1.2 _ hsucc with hz|ho
      · exact hz
      · rcases (hm'.2.2 _ hsucc).mp ho with hf|hf
        · omega
        · exact False.elim (hn hf)

theorem map_letter_mem (path : List Int) (c : Int) : 97+c ∈ path.map (fun x=>97+x) ↔ c ∈ path := by
  constructor
  · intro h
    obtain ⟨x,hx,heq⟩:=List.mem_map.mp h
    have he : x=c := by omega
    exact he ▸ hx
  · exact List.mem_map_of_mem

theorem path_output (words : List (List Int)) (next prev used path vb va ob : List Int) (start current : Int)
    (he : EncodesGraph words next prev used) (ht : TraversalState next prev used start vb ob)
    (hh : IsHead prev used start) (hp : PathPrefix next start path current) (hm : MarkedPath vb path va) :
    OutputMatchesVisited va (ob++path.map (fun c=>97+c)) := by
  refine ⟨?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨ht.2.1.1,(path_nodup words next prev used path start current he hh hp).1.map (by intro a b hab;change 97+a=97+b at hab;omega),?_⟩
    intro x hx y hy hxy
    obtain ⟨c,hc,hyc⟩:=List.mem_map.mp hy
    have hxc : x=97+c := hxy.trans hyc.symm
    rw[hxc] at hx
    have hcb:=path_member_bounds next path start current c hp hc
    have hone:=(ht.2.1.2 c hcb).mpr hx
    obtain ⟨before,after,_,hpb⟩:=path_member_prefix next path start current c hp hc
    have hz:=path_current_unvisited words next prev used before vb ob start c he ht hh hpb hcb
    omega
  · intro c hc
    rw[hm.2.2 c hc,List.mem_append,map_letter_mem,ht.2.1.2 c hc]

theorem path_scan_output (words : List (List Int)) (next prev used visited output : List Int) (start current : Int)
    (he : EncodesGraph words next prev used) (hs : PathScanState next prev used start current visited output) :
    OutputMatchesVisited visited output := by
  obtain ⟨vb,ob,path,ht,hh,hp,hm,hout,_⟩:=hs
  rw[hout]
  exact path_output words next prev used path vb visited ob start current he ht hh hp hm

theorem reach_snoc (next : List Int) (a b c : Int) (hr : NextReach next a b)
    (he : Znth b next (-1)=c) (hc : 0 ≤ c ∧ c < 26) : NextReach next a c := by
  induction hr with
  | refl => exact .step he hc (.refl _)
  | step h hm hr ih => exact .step h hm (ih he)

theorem path_current_reach (next path : List Int) (start current : Int) (hp : PathPrefix next start path current)
    (hc : 0 ≤ current ∧ current < 26) : NextReach next start current := by
  induction hp with
  | start => exact .refl _
  | step hp hb he ih => exact reach_snoc next _ _ _ (ih hb) he hc

theorem path_member_reach (next path : List Int) (start current c : Int) (hp : PathPrefix next start path current)
    (hm : c ∈ path) : NextReach next start c := by
  obtain ⟨before,after,_,hb⟩:=path_member_prefix next path start current c hp hm
  exact path_current_reach next before start c hb (path_member_bounds next path start current c hp hm)

theorem path_first (next path : List Int) (start current : Int) (hp : PathPrefix next start path current) :
    (path=[] ∧ current=start) ∨ ∃ rest successor,path=start::rest ∧ (0 ≤ start ∧ start < 26) ∧
      Znth start next (-1)=successor ∧ PathPrefix next successor rest current := by
  induction hp with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | @step path current successor hp hc he ih =>
    rcases ih with ⟨hemp,hcur⟩|⟨rest,succ,heq,hs,hedge,hrest⟩
    · rw[hcur] at he
      rw[hemp,hcur]
      exact Or.inr ⟨[],successor,rfl,hcur ▸ hc,he,.start⟩
    · exact Or.inr ⟨rest++[current],succ,by rw[heq];rfl,hs,hedge,.step hrest hc he⟩

theorem reach_in_completed (next : List Int) (start target : Int) (hr : NextReach next start target)
    (hs : 0 ≤ start ∧ start < 26) (path : List Int) (hp : PathPrefix next start path (-1)) : target ∈ path := by
  induction hr generalizing path with
  | refl c =>
    rcases path_first next path c (-1) hp with ⟨_,hbad⟩|⟨rest,succ,heq,_⟩
    · omega
    · rw[heq];exact List.mem_cons_self
  | @step start mid target he hm hr ih =>
    rcases path_first next path start (-1) hp with ⟨_,hbad⟩|⟨rest,succ,heq,_,hedge,hrest⟩
    · omega
    · have hsm : succ=mid := hedge.symm.trans he
      rw[hsm] at hrest
      rw[heq]
      exact List.mem_cons_of_mem _ (ih hm rest hrest)

theorem completed_add (next prev used path vb va : List Int) (start : Int)
    (hh : IsHead prev used start) (hp : PathPrefix next start path (-1))
    (hc : CompletedHeadSet next prev used start vb) (hm : MarkedPath vb path va) :
    CompletedHeadSet next prev used (start+1) va := by
  refine ⟨hm.2.1,?_⟩
  intro c hcb
  rw[hm.2.2 c hcb]
  constructor
  · rintro (hold|hpath)
    · obtain ⟨head,hb,hh',hr⟩:=(hc.2 c hcb).mp hold
      exact ⟨head,by omega,hh',hr⟩
    · exact ⟨start,by have hb:=hh.1;omega,hh,path_member_reach next path start (-1) c hp hpath⟩
  · rintro ⟨head,hb,hh',hr⟩
    by_cases he : head=start
    · rw[he] at hr
      exact Or.inr (reach_in_completed next start c hr hh.1 path hp)
    · exact Or.inl ((hc.2 c hcb).mpr ⟨head,by omega,hh',hr⟩)

theorem path_finish (words : List (List Int)) (next prev used visited output : List Int) (start : Int)
    (he : EncodesGraph words next prev used) (hs : PathScanState next prev used start (-1) visited output) :
    TraversalState next prev used (start+1) visited output := by
  obtain ⟨vb,ob,path,ht,hh,hp,hm,hout,_⟩:=hs
  rw[hout]
  exact ⟨completed_add next prev used path vb visited start hh hp ht.1 hm,
    path_output words next prev used path vb visited ob start (-1) he ht hh hp hm,.head ht.2.2 hh.1 hh hp⟩

theorem traversal_skip (next prev used visited output : List Int) (start : Int)
    (ht : TraversalState next prev used start visited output) (hb : 0 ≤ start ∧ start < 26)
    (hh : ¬IsHead prev used start) : TraversalState next prev used (start+1) visited output := by
  refine ⟨⟨ht.1.1,?_⟩,ht.2.1,.skip ht.2.2 hb hh⟩
  intro c hc
  rw[ht.1.2 c hc]
  constructor
  · rintro ⟨head,hhead,hh',hr⟩;exact ⟨head,by omega,hh',hr⟩
  · rintro ⟨head,hhead,hh',hr⟩
    have hneq : head ≠ start := by intro he;exact hh (he ▸ hh')
    exact ⟨head,by omega,hh',hr⟩

theorem coverage_step (used visited : List Int) (i : Int) (hs : CoverageScanState used visited i)
    (hi : 0 ≤ i ∧ i < 26) (hc : Znth i used 0=0 ∨ Znth i visited 0 ≠ 0) : CoverageScanState used visited (i+1) := by
  refine ⟨hs.1,hs.2.1,?_⟩
  intro c hb hu
  by_cases he : c=i
  · subst c
    rcases hc with hz|hn
    · omega
    · exact (hs.2.1.2 i hi).resolve_left hn
  · exact hs.2.2 c (by omega) hu

theorem traversal_bounds (next prev used output : List Int) (bound c : Int)
    (ht : OrderedTraversal next prev used bound output) (hc : c ∈ output) : LowercaseLetter c := by
  induction ht with
  | zero => exact False.elim (List.not_mem_nil hc)
  | skip ht hb hh ih => exact ih hc
  | @head bound output path ht hb hh hp ih =>
    rcases List.mem_append.mp hc with hc|hc
    · exact ih hc
    · obtain ⟨x,hx,heq⟩:=List.mem_map.mp hc
      have hb:=path_member_bounds next path bound (-1) x hp hx
      unfold LowercaseLetter
      omega

theorem path_output_bounds (next prev used visited output : List Int) (start current c : Int)
    (hs : PathScanState next prev used start current visited output) (hc : c ∈ output) : LowercaseLetter c := by
  obtain ⟨vb,ob,path,ht,hh,hp,hm,hout,_⟩:=hs
  rw[hout] at hc
  rcases List.mem_append.mp hc with hc|hc
  · exact traversal_bounds next prev used ob start c ht.2.2 hc
  · obtain ⟨x,hx,heq⟩:=List.mem_map.mp hc
    have hb:=path_member_bounds next path start current x hp hx
    unfold LowercaseLetter
    omega

theorem output_length_bound (output : List Int) (hn : output.Nodup)
    (hb : ∀ c,c ∈ output → LowercaseLetter c) : Zlength output ≤ 26 := by
  let alphabet:=(List.range 26).map (fun n:Nat=>(97:Int)+n)
  have hsub : output ⊆ alphabet := by
    intro c hc
    have hc':=hb c hc
    unfold LowercaseLetter at hc'
    apply List.mem_map.mpr
    exact ⟨(c-97).toNat,List.mem_range.mpr (by omega),by omega⟩
  have hlen:=(List.subperm_of_subset hn hsub).length_le
  dsimp only[alphabet] at hlen
  simp only[List.length_map,List.length_range] at hlen
  simp only[Zlength,Int.ofNat_eq_coe]
  omega

theorem pivot_unique (text before1 before2 after1 after2 : List Int) (x : Int) (hn : text.Nodup)
    (h1 : text=before1++x::after1) (h2 : text=before2++x::after2) : before1=before2 ∧ after1=after2 := by
  have hnd:=hn
  rw[h1] at hnd
  have hparts:=List.nodup_append.mp hnd
  have hnotbefore : x ∉ before1 := by
    intro hx
    exact hparts.2.2 x hx x List.mem_cons_self rfl
  have hnotafter:=hparts.2.1.notMem
  have he:=(List.append_cons_inj_of_notMem hnotbefore hnotafter).mp (h1.symm.trans h2)
  exact ⟨he.1,he.2.2⟩

theorem chain_occurs (word text : List Int) (hne : word ≠ []) (hn : text.Nodup)
    (hsub : word ⊆ text)
    (hadj : ∀ pfx x y suffix,word=pfx++x::y::suffix → ∃ before after,text=before++x::y::after) :
    OccursContiguously word text := by
  induction word with
  | nil => exact False.elim (hne rfl)
  | cons x tail ih =>
    cases tail with
    | nil =>
      obtain ⟨before,after,heq⟩:=List.mem_iff_append.mp (hsub List.mem_cons_self)
      exact ⟨before,after,by simpa only[List.append_assoc,List.singleton_append] using heq⟩
    | cons y rest =>
      obtain ⟨before1,after1,h1⟩:=hadj [] x y rest rfl
      have ht : OccursContiguously (y::rest) text := by
        apply ih (List.cons_ne_nil _ _) (fun z hz=>hsub (List.mem_cons_of_mem _ hz))
        intro pfx a b suffix heq
        exact hadj (x::pfx) a b suffix (by rw[heq];rfl)
      obtain ⟨before2,after2,h2⟩:=ht
      have hp:=pivot_unique text (before1++[x]) before2 after1 (rest++after2) y hn
        (by simpa only[List.append_assoc,List.singleton_append] using h1)
        (by simpa only[List.append_assoc,List.cons_append] using h2)
      exact ⟨before1,after2,by rw[h1,hp.2];simp only[List.append_assoc,List.cons_append]⟩

theorem path_consecutive_or_last (next path : List Int) (start endpoint x y : Int)
    (hp : PathPrefix next start path endpoint) (hx : x ∈ path) (he : Znth x next (-1)=y) :
    (∃ before after,path=before++x::y::after) ∨ (∃ before,path=before++[x] ∧ endpoint=y) := by
  induction hp with
  | start => exact False.elim (List.not_mem_nil hx)
  | @step path current successor hp hc hedge ih =>
    rcases List.mem_append.mp hx with hx|hx
    · rcases ih hx with ⟨before,after,h⟩|⟨before,h,hcur⟩
      · exact Or.inl ⟨before,after++[current],by rw[h,List.append_assoc];rfl⟩
      · exact Or.inl ⟨before,[],by rw[h,hcur,List.append_assoc];rfl⟩
    · have hxc:=List.mem_singleton.mp hx
      exact Or.inr ⟨path,by rw[hxc],by rw[← hxc] at hedge;exact hedge.symm.trans he⟩

theorem ordered_consecutive (next prev used output : List Int) (bound x y : Int)
    (ht : OrderedTraversal next prev used bound output) (hx : 97+x ∈ output)
    (he : Znth x next (-1)=y) (hy : 0 ≤ y) : ∃ before after,output=before++(97+x)::(97+y)::after := by
  induction ht with
  | zero => exact False.elim (List.not_mem_nil hx)
  | skip ht hb hh ih => exact ih hx
  | @head bound output path ht hb hh hp ih =>
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨before,after,h⟩:=ih hx
      exact ⟨before,after++path.map (fun c=>97+c),by rw[h,List.append_assoc];rfl⟩
    · have hxp:=(map_letter_mem path x).mp hx
      rcases path_consecutive_or_last next path bound (-1) x y hp hxp he with ⟨before,after,h⟩|⟨before,h,hbad⟩
      · exact ⟨output++before.map (fun c=>97+c),after.map (fun c=>97+c),by
          rw[h,List.map_append,List.map_cons,List.map_cons,List.append_assoc]⟩
      · omega

theorem reach_used (words : List (List Int)) (next prev used : List Int) (start target : Int)
    (he : EncodesGraph words next prev used) (hr : NextReach next start target)
    (hs : 0 ≤ start ∧ start < 26) (hu : Znth start used 0=1) : Znth target used 0=1 := by
  induction hr with
  | refl => exact hu
  | @step start mid target hedge hm hr ih =>
    apply ih hm
    exact (he.2.2.2.2.1 mid hm).mpr (adjacent_used words _ _ ((he.2.2.2.2.2.1 start mid hs hm).mp hedge)).2

theorem adjacent_decomposition (words : List (List Int)) (word pfx suffix : List Int) (x y : Int)
    (hw : word ∈ words) (hd : word=pfx++x::y::suffix) : AdjacentInWords words x y := by
  refine ⟨word,Zlength pfx,hw,Zlength_nonneg _,?_,?_,?_⟩
  · rw[hd,Zlength_app,Zlength_cons,Zlength_cons]
    have hn:=Zlength_nonneg suffix
    omega
  · rw[hd,app_Znth2 0 pfx _ _ (le_refl _),Int.sub_self,Znth0_cons]
  · rw[hd,app_Znth2 0 pfx _ _ (by omega),show Zlength pfx+1-Zlength pfx=1 by omega]
    rfl

theorem covered_letter (words : List (List Int)) (next prev used visited output : List Int) (c : Int)
    (he : EncodesGraph words next prev used) (hc : CoverageScanState used visited 26)
    (hm : OutputMatchesVisited visited output) (hb : LowercaseLetter c) (hu : UsedInWords words c) : c ∈ output := by
  have hcb : 0 ≤ c-97 ∧ c-97 < 26 := by unfold LowercaseLetter at hb;omega
  have hcu : Znth (c-97) used 0=1 := (he.2.2.2.2.1 _ hcb).mpr (by rw[show 97+(c-97)=c by omega];exact hu)
  have hv:=(hm.2 _ hcb).mp (hc.2.2 _ hcb hcu)
  rwa[show 97+(c-97)=c by omega] at hv

theorem output_used (words : List (List Int)) (next prev used visited output : List Int) (c : Int)
    (he : EncodesGraph words next prev used) (ht : TraversalState next prev used 26 visited output)
    (hc : c ∈ output) : UsedInWords words c := by
  have hb:=traversal_bounds next prev used output 26 c ht.2.2 hc
  have hcb : 0 ≤ c-97 ∧ c-97 < 26 := by unfold LowercaseLetter at hb;omega
  have hv:=(ht.2.1.2 _ hcb).mpr (by rw[show 97+(c-97)=c by omega];exact hc)
  obtain ⟨head,hh,hh',hr⟩:=(ht.1.2 _ hcb).mp hv
  have hu:=reach_used words next prev used head (c-97) he hr hh'.1 hh'.2.1
  have hm:=(he.2.2.2.2.1 _ hcb).mp hu
  rwa[show 97+(c-97)=c by omega] at hm

theorem successful_restoration (given : List (List Int)) (next prev used visited output : List Int)
    (hp : Pre given) (he : EncodesGraph given next prev used)
    (ht : TraversalState next prev used 26 visited output) (hc : CoverageScanState used visited 26) : GoodRestoration given output := by
  have include_word : ∀ word,word ∈ given → word ⊆ output := by
    intro word hw c hcw
    exact covered_letter given next prev used visited output c he hc ht.2.1
      (forall_mem (forall_mem hp.2 word hw).2 c hcw) ⟨word,hw,hcw⟩
  refine ⟨ht.2.1.1,?_,?_⟩
  · intro c
    exact ⟨output_used given next prev used visited output c he ht,fun ⟨w,hw,hcw⟩=>include_word w hw hcw⟩
  · intro word hw
    have hword:=forall_mem hp.2 word hw
    apply chain_occurs word output (by intro hn;rw[hn,Zlength_nil] at hword;omega) ht.2.1.1 (include_word word hw)
    intro pfx x y suffix hdecomp
    have hxin : x ∈ word := by rw[hdecomp];exact List.mem_append_right _ List.mem_cons_self
    have hyin : y ∈ word := by rw[hdecomp];exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hxb:=forall_mem hword.2 x hxin
    have hyb:=forall_mem hword.2 y hyin
    have hx : 0 ≤ x-97 ∧ x-97 < 26 := by unfold LowercaseLetter at hxb;omega
    have hy : 0 ≤ y-97 ∧ y-97 < 26 := by unfold LowercaseLetter at hyb;omega
    have hadj:=adjacent_decomposition given word pfx suffix x y hw hdecomp
    have hn : Znth (x-97) next (-1)=y-97 := (he.2.2.2.2.2.1 _ _ hx hy).mpr (by
      rw[show 97+(x-97)=x by omega,show 97+(y-97)=y by omega];exact hadj)
    have hout:=ordered_consecutive next prev used output 26 (x-97) (y-97) ht.2.2
      (by rw[show 97+(x-97)=x by omega];exact include_word word hw hxin) hn hy.1
    rwa[show 97+(x-97)=x by omega,show 97+(y-97)=y by omega] at hout

theorem nodup_nth_injective (xs : List Int) (i j : Int) (hn : xs.Nodup)
    (hi : 0 ≤ i ∧ i < Zlength xs) (hj : 0 ≤ j ∧ j < Zlength xs) (he : Znth i xs 0=Znth j xs 0) : i=j := by
  have hin : i.toNat < xs.length := by change 0 ≤ i ∧ i < (xs.length:Int) at hi;omega
  have hjn : j.toNat < xs.length := by change 0 ≤ j ∧ j < (xs.length:Int) at hj;omega
  change xs.getD i.toNat 0=xs.getD j.toNat 0 at he
  rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hin,List.getElem?_eq_getElem hjn] at he
  have heq:=(hn.getElem_inj_iff (hi:=hin) (hj:=hjn)).mp he
  omega

theorem member_nth (xs : List Int) (x : Int) (hx : x ∈ xs) : ∃ i:Int,0 ≤ i ∧ i < Zlength xs ∧ Znth i xs 0=x := by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by omega,?_,?_⟩
  · change (i:Int) < (xs.length:Int);omega
  · change xs.getD i 0=x
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact he

theorem adjacent_in_text (words : List (List Int)) (text : List Int) (x y : Int)
    (hg : GoodRestoration words text) (ha : AdjacentInWords words x y) :
    ∃ i,0 ≤ i ∧ i+1 < Zlength text ∧ Znth i text 0=x ∧ Znth (i+1) text 0=y := by
  obtain ⟨word,j,hw,hj,hjb,hx,hy⟩:=ha
  obtain ⟨before,after,he⟩:=hg.2.2 word hw
  have hbn:=Zlength_nonneg before
  have han:=Zlength_nonneg after
  refine ⟨Zlength before+j,by omega,?_,?_,?_⟩
  · rw[he,Zlength_app,Zlength_app];omega
  · rw[he,List.append_assoc,app_Znth2 0 before _ _ (by omega),show Zlength before+j-Zlength before=j by omega,
      nth_app_left word after j 0 (by omega)];exact hx
  · rw[he,List.append_assoc,app_Znth2 0 before _ _ (by omega),show Zlength before+j+1-Zlength before=j+1 by omega,
      nth_app_left word after (j+1) 0 (by omega)];exact hy

theorem good_compatible (words : List (List Int)) (text : List Int) (hg : GoodRestoration words text) : CompatibleWords words := by
  refine ⟨?_,?_,?_⟩
  · intro word hw
    obtain ⟨before,after,he⟩:=hg.2.2 word hw
    have hn:=hg.1
    rw[he] at hn
    exact hn.of_append_left.of_append_right
  · intro a b c hab hac
    obtain ⟨i,hi,hib,hia,hib'⟩:=adjacent_in_text words text a b hg hab
    obtain ⟨j,hj,hjb,hja,hjc⟩:=adjacent_in_text words text a c hg hac
    have heq:=nodup_nth_injective text i j hg.1 (by omega) (by omega) (hia.trans hja.symm)
    rw[heq] at hib'
    exact hib'.symm.trans hjc
  · intro a b c hac hbc
    obtain ⟨i,hi,hib,hia,hic⟩:=adjacent_in_text words text a c hg hac
    obtain ⟨j,hj,hjb,hjb',hjc⟩:=adjacent_in_text words text b c hg hbc
    have heq:=nodup_nth_injective text (i+1) (j+1) hg.1 (by omega) (by omega) (hic.trans hjc.symm)
    have he : i=j := by omega
    rw[he] at hia
    exact hia.symm.trans hjb'

theorem good_index_reachable (words : List (List Int)) (text next prev used : List Int) (i c : Int)
    (he : EncodesGraph words next prev used) (hg : GoodRestoration words text)
    (hi : 0 ≤ i ∧ i < Zlength text) (hc : 0 ≤ c ∧ c < 26) (hchar : Znth i text 0=97+c) :
    ∃ head,IsHead prev used head ∧ NextReach next head c := by
  generalize hn : i.toNat=n
  induction n using Nat.strong_induction_on generalizing i c with
  | h n ih =>
    have hp:=he.2.2.1.2 c hc
    by_cases hm : Znth c prev (-1)= -1
    · refine ⟨c,⟨hc,?_,hm⟩,.refl c⟩
      exact (he.2.2.2.2.1 c hc).mpr ((hg.2.1 (97+c)).mp (hchar ▸ SumLib.Znth_In_Zlength text 0 i hi))
    · have hpred : 0 ≤ Znth c prev (-1) ∧ Znth c prev (-1) < 26 := by omega
      have ha:=(he.2.2.2.2.2.2 _ c hpred hc).mp rfl
      obtain ⟨j,hj,hjb,hjp,hjc⟩:=adjacent_in_text words text _ _ hg ha
      have hij:=nodup_nth_injective text (j+1) i hg.1 (by omega) hi (hjc.trans hchar.symm)
      obtain ⟨head,hh,hr⟩:=ih j.toNat (by omega) j (Znth c prev (-1)) (by omega) hpred hjp rfl
      exact ⟨head,hh,reach_snoc next head _ c hr ((he.2.2.2.2.2.1 _ c hpred hc).mpr ha) hc⟩

theorem unvisited_impossible (words : List (List Int)) (next prev used visited output : List Int) (c : Int)
    (he : EncodesGraph words next prev used) (ht : TraversalState next prev used 26 visited output)
    (hc : 0 ≤ c ∧ c < 26) (hu : Znth c used 0 ≠ 0) (hv : Znth c visited 0=0) : Spec words none := by
  intro text hg
  have hu':=(he.2.2.2.1.2 c hc).resolve_left hu
  have hm:=(hg.2.1 (97+c)).mpr ((he.2.2.2.2.1 c hc).mp hu')
  obtain ⟨i,hi,hib,hchar⟩:=member_nth text (97+c) hm
  obtain ⟨head,hh,hr⟩:=good_index_reachable words text next prev used i c he hg ⟨hi,hib⟩ hc hchar
  have hv':=(ht.1.2 c hc).mpr ⟨head,hh.1,hh,hr⟩
  omega

theorem prefix_witness (word : List Int) (i x : Int) (hi : 0 ≤ i ∧ i ≤ Zlength word)
    (hx : x ∈ sublist 0 i word) : ∃ j,0 ≤ j ∧ j < i ∧ Znth j word 0=x := by
  obtain ⟨j,hj,hjb,hv⟩:=member_nth (sublist 0 i word) x hx
  have hlen : Zlength (sublist 0 i word)=i := ListLib.Zlength_sublist0 i word hi
  have hb : 0 ≤ j ∧ j < i := by omega
  have hn : Znth j (sublist 0 i word) 0=Znth j word 0 := ListLib.Znth_sublist0 0 j i word hb
  exact ⟨j,hb.1,hb.2,hn.symm.trans hv⟩

theorem duplicate_impossible (given : List (List Int)) (z i last c : Int) (next prev used seen : List Int)
    (hs : WordScanState given z i next prev used seen last) (hz : 0 ≤ z ∧ z < Zlength given)
    (hi : 0 ≤ i ∧ i < Zlength (Znth z given [])) (hc : 0 ≤ c ∧ c < 26)
    (hchar : Znth i (Znth z given []) 0=97+c) (hv : Znth c seen 0 ≠ 0) : Spec given none := by
  intro text hg
  have hone:=(hs.2.2.1.2 c hc).resolve_left hv
  obtain ⟨j,hj,hji,hcharj⟩:=prefix_witness _ i (97+c) ⟨hi.1,le_of_lt hi.2⟩ ((hs.2.2.2.1 c hc).mp hone)
  have hn:=(good_compatible given text hg).1 _ (SumLib.Znth_In_Zlength given [] z hz)
  have heq:=nodup_nth_injective _ j i hn (by omega) hi (hcharj.trans hchar.symm)
  omega

theorem adjacent_processed (given : List (List Int)) (z i a b : Int)
    (hz : 0 ≤ z ∧ z < Zlength given) (hi : 0 ≤ i ∧ i ≤ Zlength (Znth z given []))
    (ha : AdjacentInWords (sublist 0 z given++[sublist 0 i (Znth z given [])]) a b) : AdjacentInWords given a b := by
  rcases (adjacent_snoc _ _ a b).mp ha with ⟨w,j,hw,h⟩|⟨j,hj,hjb,hja,hjb'⟩
  · exact ⟨w,j,sublist_member given 0 z w hw,h⟩
  · have hlen : Zlength (sublist 0 i (Znth z given []))=i := ListLib.Zlength_sublist0 i _ hi
    have h1 : Znth j (sublist 0 i (Znth z given [])) 0=Znth j (Znth z given []) 0 :=
      ListLib.Znth_sublist0 0 j i _ (by omega)
    have h2 : Znth (j+1) (sublist 0 i (Znth z given [])) 0=Znth (j+1) (Znth z given []) 0 :=
      ListLib.Znth_sublist0 0 (j+1) i _ (by omega)
    exact ⟨Znth z given [],j,SumLib.Znth_In_Zlength given [] z hz,hj,by omega,h1.symm.trans hja,h2.symm.trans hjb'⟩

theorem current_adjacent (given : List (List Int)) (z i last c : Int) (next prev used seen : List Int)
    (hs : WordScanState given z i next prev used seen last) (hz : 0 ≤ z ∧ z < Zlength given)
    (hi : 0 ≤ i ∧ i < Zlength (Znth z given [])) (hl : 0 ≤ last)
    (hchar : Znth i (Znth z given []) 0=97+c) : AdjacentInWords given (97+last) (97+c) := by
  rcases hs.2.2.2.2 with ⟨hz,hm⟩|⟨hip,hlast⟩
  · omega
  · exact ⟨Znth z given [],i-1,SumLib.Znth_In_Zlength given [] z hz,by omega,by omega,by omega,
      by rw[show i-1+1=i by omega];exact hchar⟩

theorem outgoing_impossible (given : List (List Int)) (z i last c : Int) (next prev used seen : List Int)
    (hs : WordScanState given z i next prev used seen last) (hz : 0 ≤ z ∧ z < Zlength given)
    (hi : 0 ≤ i ∧ i < Zlength (Znth z given [])) (hl : 0 ≤ last ∧ last < 26) (hc : 0 ≤ c ∧ c < 26)
    (hchar : Znth i (Znth z given []) 0=97+c) (hn : 0 ≤ Znth last next 0) (hconf : Znth last next 0 ≠ c) : Spec given none := by
  intro text hg
  have he:=hs.2.1
  have hd:=Znth_indep next last (-1) 0 (by rw[he.2.1.1];exact hl)
  have hb:=he.2.1.2 last hl
  have hold : 0 ≤ Znth last next 0 ∧ Znth last next 0 < 26 := by omega
  have ha:=(he.2.2.2.2.2.1 last _ hl hold).mp hd
  have ha':=adjacent_processed given z i _ _ hz ⟨hi.1,le_of_lt hi.2⟩ ha
  have hcur:=current_adjacent given z i last c next prev used seen hs hz hi hl.1 hchar
  have heq:=(good_compatible given text hg).2.1 _ _ _ ha' hcur
  omega

theorem incoming_impossible (given : List (List Int)) (z i last c : Int) (next prev used seen : List Int)
    (hs : WordScanState given z i next prev used seen last) (hz : 0 ≤ z ∧ z < Zlength given)
    (hi : 0 ≤ i ∧ i < Zlength (Znth z given [])) (hl : 0 ≤ last ∧ last < 26) (hc : 0 ≤ c ∧ c < 26)
    (hchar : Znth i (Znth z given []) 0=97+c) (hn : 0 ≤ Znth c prev 0) (hconf : Znth c prev 0 ≠ last) : Spec given none := by
  intro text hg
  have he:=hs.2.1
  have hd:=Znth_indep prev c (-1) 0 (by rw[he.2.2.1.1];exact hc)
  have hb:=he.2.2.1.2 c hc
  have hold : 0 ≤ Znth c prev 0 ∧ Znth c prev 0 < 26 := by omega
  have ha:=(he.2.2.2.2.2.2 _ c hold hc).mp hd
  have ha':=adjacent_processed given z i _ _ hz ⟨hi.1,le_of_lt hi.2⟩ ha
  have hcur:=current_adjacent given z i last c next prev used seen hs hz hi hl.1 hchar
  have heq:=(good_compatible given text hg).2.2 _ _ _ ha' hcur
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib
