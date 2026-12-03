import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib
open AUXLib

def Pre (_n : Int) (missing : List Int) (known : Int → Prop) : Prop :=
  missing.Nodup ∧ mono_inc missing ∧ ∃ q, known q
def CanPass (n missing_question : Int) (known : Int → Prop) : Prop :=
  ∀ q, 1≤q ∧ q≤n → q=missing_question ∨ known q
def QuestionResult (n : Int) (known : Int → Prop) (missing_question result : Int) : Prop :=
  (result=1 ∧ CanPass n missing_question known) ∨ (result=0 ∧ ¬CanPass n missing_question known)
def Spec (n : Int) (missing : List Int) (known : Int → Prop) (out : List Int) : Prop :=
  List.Forall₂ (QuestionResult n known) missing out
def KnownFlagsBridge (n : Int) (known : Int → Prop) (flags : List Int) : Prop :=
  Zlength flags=n+1 ∧ ∀ q, 1≤q ∧ q≤n → (known q ∧ Znth q flags 0≠0) ∨ (¬known q ∧ Znth q flags 0=0)
def ResultDigitByte (result byte : Int) : Prop := (result=0 ∧ byte=48) ∨ (result=1 ∧ byte=49)
def ResultStringBridge (out bytes : List Int) : Prop :=
  Zlength bytes=Zlength out+1 ∧ List.Forall₂ ResultDigitByte out (sublist 0 (Zlength out) bytes) ∧ Znth (Zlength out) bytes 0=0

def UnknownPrefixSummary (n : Int) (known : Int → Prop) (next unknown only : Int) : Prop :=
  (1≤next ∧ next≤n+1) ∧
  ((unknown=0 ∧ ∀ q, 1≤q ∧ q<next → known q) ∨
   (unknown=1 ∧ (1≤only ∧ only<next) ∧ ¬known only ∧ ∀ q, 1≤q ∧ q<next → q=only ∨ known q) ∨
   (2≤unknown ∧ ∃ q1 q2, (1≤q1 ∧ q1<next) ∧ (1≤q2 ∧ q2<next) ∧ q1≠q2 ∧ ¬known q1 ∧ ¬known q2))
def ResultPrefix (n : Int) (missing : List Int) (known : Int → Prop) (upto : Int) (out bytes : List Int) : Prop :=
  Zlength out=upto ∧ Zlength bytes=upto ∧ Spec n (sublist 0 upto missing) known out ∧ List.Forall₂ ResultDigitByte out bytes

theorem unknown_step (n : Int) (known : Int → Prop) (q unknown only : Int)
    (hq : 1≤q ∧ q≤n) (hs : UnknownPrefixSummary n known q unknown only) (hu : ¬known q) :
    UnknownPrefixSummary n known (q+1) (unknown+1) q := by
  refine ⟨by omega,?_⟩
  rcases hs.2 with ⟨hz,hall⟩ | ⟨ho,honly,hnu,hall⟩ | ⟨hm,q1,q2,hq1,hq2,hne,hn1,hn2⟩
  · apply Or.inr ∘ Or.inl
    refine ⟨by omega,by omega,hu,?_⟩
    intro x hx
    by_cases he : x=q
    · exact Or.inl he
    · exact Or.inr (hall x (by omega))
  · exact Or.inr (Or.inr ⟨by omega,only,q,by omega,by omega,by omega,hnu,hu⟩)
  · exact Or.inr (Or.inr ⟨by omega,q1,q2,by omega,by omega,hne,hn1,hn2⟩)

theorem known_step (n : Int) (known : Int → Prop) (q unknown only : Int)
    (hq : 1≤q ∧ q≤n) (hs : UnknownPrefixSummary n known q unknown only) (hk : known q) :
    UnknownPrefixSummary n known (q+1) unknown only := by
  refine ⟨by omega,?_⟩
  rcases hs.2 with ⟨hz,hall⟩ | ⟨ho,honly,hnu,hall⟩ | ⟨hm,q1,q2,hq1,hq2,hne,hn1,hn2⟩
  · refine Or.inl ⟨hz,?_⟩
    intro x hx
    by_cases he : x=q
    · exact he ▸ hk
    · exact hall x (by omega)
  · apply Or.inr ∘ Or.inl
    refine ⟨ho,by omega,hnu,?_⟩
    intro x hx
    by_cases he : x=q
    · exact Or.inr (he ▸ hk)
    · exact hall x (by omega)
  · exact Or.inr (Or.inr ⟨hm,q1,q2,by omega,by omega,hne,hn1,hn2⟩)

private theorem forall2_append {A B : Type} {R : A → B → Prop} {xs zs : List A} {ys ws : List B}
    (hxy : List.Forall₂ R xs ys) (hzw : List.Forall₂ R zs ws) : List.Forall₂ R (xs++zs) (ys++ws) := by
  induction hxy with
  | nil => exact hzw
  | cons hab hrest ih => exact .cons hab ih

theorem result_prefix_extend (n : Int) (missing : List Int) (known : Int → Prop) (i : Int)
    (out bytes : List Int) (result byte : Int) (hi : 0≤i ∧ i<Zlength missing)
    (hp : ResultPrefix n missing known i out bytes)
    (hr : QuestionResult n known (Znth i missing 0) result) (hb : ResultDigitByte result byte) :
    ResultPrefix n missing known (i+1) (out++[result]) (bytes++[byte]) := by
  obtain ⟨ho,hbLen,hspec,hdigit⟩ := hp
  refine ⟨?_,?_,?_,?_⟩
  · rw [Zlength_app,Zlength_cons,Zlength_nil,ho];omega
  · rw [Zlength_app,Zlength_cons,Zlength_nil,hbLen];omega
  · unfold Spec at hspec ⊢
    rw [sublist_split 0 (i+1) i missing (by omega) (by omega),sublist_single 0 i missing hi]
    exact forall2_append hspec (.cons hr .nil)
  · exact forall2_append hdigit (.cons hb .nil)

theorem pass_all (n : Int) (known : Int → Prop) (only missing : Int)
    (hs : UnknownPrefixSummary n known (n+1) 0 only) : CanPass n missing known := by
  rcases hs.2 with ⟨hz,hall⟩ | ⟨ho,rest⟩ | ⟨hm,rest⟩
  · intro x hx; exact Or.inr (hall x (by omega))
  · omega
  · omega

theorem pass_only (n : Int) (known : Int → Prop) (only : Int)
    (hs : UnknownPrefixSummary n known (n+1) 1 only) : CanPass n only known := by
  rcases hs.2 with ⟨hz,rest⟩ | ⟨ho,hb,hn,hall⟩ | ⟨hm,rest⟩
  · omega
  · intro x hx; exact hall x (by omega)
  · omega

theorem fail_many (n : Int) (known : Int → Prop) (unknown only missing : Int)
    (hu : 2≤unknown) (hs : UnknownPrefixSummary n known (n+1) unknown only) : ¬CanPass n missing known := by
  intro hpass
  rcases hs.2 with ⟨hz,rest⟩ | ⟨ho,rest⟩ | ⟨hm,q1,q2,hq1,hq2,hne,hn1,hn2⟩
  · omega
  · omega
  · rcases hpass q1 (by omega) with he1 | hk1
    · rcases hpass q2 (by omega) with he2 | hk2
      · exact hne (he1.trans he2.symm)
      · exact hn2 hk2
    · exact hn1 hk1

theorem fail_other (n : Int) (known : Int → Prop) (only missing : Int)
    (hne : missing≠only) (hs : UnknownPrefixSummary n known (n+1) 1 only) : ¬CanPass n missing known := by
  intro hpass
  rcases hs.2 with ⟨hz,rest⟩ | ⟨ho,hb,hn,hall⟩ | ⟨hm,rest⟩
  · omega
  · rcases hpass only (by omega) with he | hk
    · exact hne he.symm
    · exact hn hk
  · omega

theorem result_prefix_finish (n : Int) (missing : List Int) (known : Int → Prop) (upto : Int)
    (out bytes : List Int) (hu : upto=Zlength missing) (hp : ResultPrefix n missing known upto out bytes) :
    Spec n missing known out ∧ ResultStringBridge out (bytes++[0]) := by
  obtain ⟨ho,hb,hs,hd⟩ := hp
  rw [hu,sublist_self missing (Zlength missing) rfl] at hs
  refine ⟨hs,?_,?_,?_⟩
  · rw [Zlength_app,Zlength_cons,Zlength_nil];omega
  · have he : Zlength out=Zlength bytes := by omega
    rw [he,sublist_app_exact1];exact hd
  · have he : Zlength out=Zlength bytes := by omega
    rw [he,app_Znth2 0 bytes [0] (Zlength bytes) (by omega),Int.sub_self]
    rfl
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib
