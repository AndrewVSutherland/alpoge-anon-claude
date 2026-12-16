module

public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.RationalPointApproximation.FamilyOperations.Matrix
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.AbsZeroCoeInjectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem dataLeLog : ∃ C : ℝ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (mvPolynomialInProof_7 : Fin k → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 v) R₀), (∀ v, w.A.IsFiniteStepGenerated (mvPolynomialInProof_7 v)) →
    1 ≤ k → 1 ≤ R₀ → ∀ H : ℕ, 1 ≤ H → (∀ v, |ν v| ≤ H) → (∀ v, ν v ≠ 0) →
    w.d.D ((dataInProof hν mvPolynomialInProof_7 R₀ hz).saturatedFiltration.fiber ((0 : ℚ), (1 : ℚ))) ≤ ∑ v, w.d.D (mvPolynomialInProof_7 v) +
      C * k ^ 2 * Real.log (2 * H) * ∑ v, radius (mvPolynomialInProof_7 v) ^ 2 + C * k * R₀ * Real.log (2 * k * R₀) := by
  obtain ⟨C, hC⟩ := ArtinLSeries.NodeInterpolation.TaylorMatrix.logBound_301
  refine ⟨C, fun w k ν hν mvPolynomialInProof_7 R₀ hz hfin hk hR H hH realInProof_57 realInProof_32 => ?_⟩
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A k := ZeroFreeHalfPlane.castFin (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
    (pairwiseNeOnePoint hν) mvPolynomialInProof_7 R₀ hz hfin (Finset.univ.sup fun v => maxEntryNatAbs (matrixInProof_13 (ν v)))
    (fun v => Finset.le_sup (f := fun v => maxEntryNatAbs (matrixInProof_13 (ν v))) (Finset.mem_univ v))
  have hoff : E.subalgebraMvPolynomial ((0 : ℚ), (1 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [mvPolynomialIdentity_46 E.toData (fun v => E.cast v)]
    simp [mvPolynomialInProof_32, E, ZeroFreeHalfPlane.castFin, matrixInProof_13, realInProof_32 v]
  have key := hC w.A w.d k E (fun v => ((ν v : ℤ) : OnePoint ℤ)) H R₀ 0 hk
    (fun a b hab => hν (OnePoint.coe_injective hab)) hH
    (fun v c hc => by
      have := OnePoint.coe_injective hc
      subst this
      exact realInProof_57 v)
    (fun v => rfl) (fun v => rfl) hR (by simpa using hoff)
  have hE : dataInProof hν mvPolynomialInProof_7 R₀ hz = E.toData := rfl
  rw [hE, BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hoff]
  simp only [Int.cast_zero, abs_zero, add_zero] at key
  exact key

end ArtinLSeries.CutOutInWeightImpl.AbsZeroCoeInjectiveTheory
