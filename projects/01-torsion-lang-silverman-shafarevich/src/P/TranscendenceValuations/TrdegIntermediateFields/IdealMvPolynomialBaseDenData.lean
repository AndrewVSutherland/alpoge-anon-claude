import P.TranscendenceValuations.TrdegIntermediateFields.Quantitative

set_option autoImplicit false
namespace UniformBounds
open GT

def IntermediateFieldEncardCondition : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
  {W : IntermediateField k K | GeneralType k W}.Finite
def IdealMvPolynomialBaseDenData : Prop := ∀ (k K W : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Field W] [Algebra k W],
  (⊤ : IntermediateField k K).FG → GeneralType k W → Finite (W →ₐ[k] K)

end UniformBounds
