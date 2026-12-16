module

public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.RationalPointApproximation.FamilyOperations.SupportMonomialLeDist2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem supportMonomialLeLog_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {t : ℝ≥0} (ht : 1 ≤ t) {R' : ℕ} {y : FamImpl w (Box q)} {R D o z S S₁ realInProof_39 : ℝ}
    (hr : FamilyOperations.ElimBoundHRData S S₁ realInProof_39) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : RationalPointInProof y R D o)
    (hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * realInProof_39) + 4 ≤ R')
    (X₀ : MixedSampleSpace → Box q) (hValuationIdentity_3 : IsUniformLocal X₀) :
    ∃ (mvPolynomialInProof_7 : Fin k → w.A.M.F) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 v) R'), (∀ v, w.A.IsFiniteStepGenerated (mvPolynomialInProof_7 v)) ∧
      (∀ v, w.d.D (mvPolynomialInProof_7 v) ≤ t * (D + S₁ ^ 6 * Real.log S)) ∧
      (∀ v, dist (mvPolynomialInProof_7 v) (t • (e.famBox_2 (ν v) y).Y X₀) ≤ t * (o + 3 * realInProof_39) + 4) ∧
      ∀ pt : ℤ × ℤ, GcdCondition ν pt →
        RationalPointInProof (aevalEqAlgebraMap hν pt t R' fun v => e.famBox_2 (ν v) y) (R' / t + o + 3 * realInProof_39 + 5 / t)
          (w.d.D ((dataInProof hν mvPolynomialInProof_7 R' hz).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 3 * realInProof_39 + 10 / t) := by
  obtain ⟨mvPolynomialInProof_7, hzI, hfin, hDt, hdist, hPolynomialMembership⟩ := supportMonomialLeDist_3 hk hν ht (R₀ := R')
    (z := fun v => e.famBox_2 (ν v) y) (fun v => rationalPointFamBox e (ν v) hr hq hz hM hR hD h)
    (le_of_eq_of_le (by ring) hR') X₀ hValuationIdentity_3
  refine ⟨mvPolynomialInProof_7, hzI, hfin, hDt, hdist, fun pt hptImpl => ?_⟩
  have e1 : (R' : ℝ) / t + o + 3 * realInProof_39 + 5 / t = R' / t + (o + 3 * realInProof_39) + 5 / t := by ring
  rw [e1]
  exact hPolynomialMembership pt hptImpl

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
