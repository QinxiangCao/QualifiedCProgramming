/-! Coq 8.20.1 `Floats/FloatClass.v`. -/
namespace Coq.Floats.FloatClass

inductive float_class : Type where
  | PNormal | NNormal | PSubn | NSubn | PZero | NZero | PInf | NInf | NaN
  deriving DecidableEq, Repr

export float_class (PNormal NNormal PSubn NSubn PZero NZero PInf NInf NaN)

end Coq.Floats.FloatClass
