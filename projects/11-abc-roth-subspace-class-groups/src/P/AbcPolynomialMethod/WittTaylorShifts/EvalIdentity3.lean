import P.AbcPolynomialMethod.WittTaylorShifts.Shift
import P.AbcPolynomialMethod.WittTaylorShifts.ENNReal
import P.AbcPolynomialMethod.WittTaylorShifts.EvalIdentity2

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps

theorem powNeZeroOut (p : ℕ) [Fact p.Prime] : ENNRealENNRealCondition p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hx⟩ := PrimeCharPCondition_6.powIdentity_182
    (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨hZ0, hMem_26⟩ := PrimeCharPCondition_6.eNNReal_7 p (s := s) (m := 2 ^ l) hx1
  exact ⟨x, hx0, hx1, hx, hZ0, hMem_26, fun i y =>
    ⟨PrimeCharPCondition_6.eNNReal_10 p s l hx i y,
      PrimeCharPCondition_6.eNNReal_8 p s l hl hx1 hx i y⟩⟩

theorem evalIdentity_211 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    SubmoduleCoeffCondition p K :=
  PrimeCharPCondition_6.evalIdentity_108 p K

end ExplicitBounds.NumberFieldAbc.GrowthSteps
