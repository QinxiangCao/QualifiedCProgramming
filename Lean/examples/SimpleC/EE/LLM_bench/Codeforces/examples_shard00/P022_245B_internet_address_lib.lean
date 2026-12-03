import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib
open AUXLib

def LowercaseNonempty (s : List Int) : Prop := 0 < Zlength s ∧ Forall (fun c => 97 ≤ c ∧ c ≤ 122) s
def RestoredInternetAddress (plain address : List Int) : Prop :=
  ∃ protocol domain context,
    (protocol=[104,116,116,112] ∨ protocol=[102,116,112]) ∧ LowercaseNonempty domain ∧
    (context=[] ∨ LowercaseNonempty context) ∧ plain=protocol++domain++[114,117]++context ∧
    address=protocol++[58,47,47]++domain++[46,114,117]++(match context with | [] => [] | _ => [47]++context)
def Pre (plain : List Int) : Prop := (1 ≤ Zlength plain ∧ Zlength plain ≤ 50) ∧
  Forall (fun c => 97 ≤ c ∧ c ≤ 122) plain ∧ ∃ address, RestoredInternetAddress plain address
def Spec := RestoredInternetAddress

theorem Forall_firstn__final_semantic {A : Type} (P : A → Prop) (n : Nat) (l : List A)
    (h : Forall P l) : Forall P (l.take n) := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  exact (Forall.iff_forall_mem.mp h) x (List.mem_of_mem_take hx)

theorem Forall_skipn__final_semantic {A : Type} (P : A → Prop) (n : Nat) (l : List A)
    (h : Forall P l) : Forall P (l.drop n) := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  exact (Forall.iff_forall_mem.mp h) x (List.mem_of_mem_drop hx)

theorem restored_address_with_context__final_semantic (plain protocol domain context : List Int)
    (hp : protocol=[104,116,116,112] ∨ protocol=[102,116,112]) (hd : LowercaseNonempty domain)
    (hc : LowercaseNonempty context) (he : plain=protocol++domain++[114,117]++context) :
    RestoredInternetAddress plain (protocol++[58,47,47]++domain++[46,114,117]++[47]++context) := by
  refine ⟨protocol,domain,context,hp,hd,Or.inr hc,he,?_⟩
  cases context with
  | nil => have hn := hc.1; change 0 < (0:Int) at hn; omega
  | cons c cs => simp only [List.append_assoc,List.singleton_append]

theorem restored_address_without_context__final_semantic (plain protocol domain : List Int)
    (hp : protocol=[104,116,116,112] ∨ protocol=[102,116,112]) (hd : LowercaseNonempty domain)
    (he : plain=protocol++domain++[114,117]) :
    RestoredInternetAddress plain (protocol++[58,47,47]++domain++[46,114,117]) := by
  refine ⟨protocol,domain,[],hp,hd,Or.inl rfl,?_,?_⟩
  · simpa only [List.append_nil] using he
  · simp only [List.append_nil]
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib
