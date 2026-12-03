import SimpleC.Verification.VCPrelude
import SimpleC.Verification.StrategyPrelude
import SimpleC.Verification.SafeExecPrelude

#check SimpleC.SL.SeparationLogic.CRules
#check AUXLib.inb
#check AUXLib.Relations.increasing
#check (AUXLib.increasing : List Int → Prop)
example {A : Type} [Order A] (chain : Nat → A) :
    AUXLib.increasing chain = AUXLib.Relations.increasing chain := rfl
example (xs : List Int) : AUXLib.increasing xs = AUXLib.ListLib.increasing xs := rfl
#check FP.BW_fix
#check MonadLib.ret

open scoped SetsNotation MonadLib.MonadNotation

example (s t : Int → Prop) (x : Int) : (s ∪ t) x ↔ s x ∨ t x := Iff.rfl
example {M : Type → Type} [MonadLib.Monad M] (m : M Nat) :
    (x <- m ;; return x) = MonadLib.bind m (fun x => MonadLib.ret x) := rfl
