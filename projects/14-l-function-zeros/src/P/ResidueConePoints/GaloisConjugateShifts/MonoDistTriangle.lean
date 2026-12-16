module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.ResDistTriangleTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monoDistTriangle {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η ε : ℝ} (hc : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) (hη : 0 ≤ η)
    (hle : δ + η ≤ ε) : PrimeAlgebraicNumbersPadicAlgClMul w ω y x' e ε := by
  obtain ⟨g, hg0, hgeImpl, hm⟩ := hc
  refine ⟨g, hg0, hgeImpl, TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hm (by linarith) fun P hP hd => ?_⟩
  have := dist_triangle (w.polynomialIdentity P y) (x P) (x' P)
  linarith [hx P hP]

end ArtinLSeries.GaloisConjugateShifts.ResDistTriangleTheory
