import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialBelowCondition

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SupportMonomialBelowCondition

def measureRes (A : SubmoduleMaskElimMaskData) (P : A.PrImpl) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂ L2Filtration.jointRankMeasure (A.resInProof P (y ⊞₂ z)) (A.resInProof P y ⊞₂ A.resInProof P z)

theorem distLeMeasureRes (A : SubmoduleMaskElimMaskData) (P : A.PrImpl) {y z : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) (hz : BinaryForms.IsIntegerStepWithin z R) :
    dist (A.resInProof P (y ⊞₂ z)) (A.resInProof P y ⊞₂ A.resInProof P z) ^ 2 ≤ 4 * R * measureRes A P y z ∧
      conePairing (A.resInProof P y) (A.resInProof P z) - conePairing y z ≤ 2 * R * measureRes A P y z := by
  have my : StepLogCondition y 1 R := supportMonomialIff.2 hy
  have idealMvPolynomial : StepLogCondition z 1 R := supportMonomialIff.2 hz
  have hAddEqBy_67 : StepLogCondition (y ⊞₂ z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos idealMvPolynomial
  have m₁ : StepLogCondition (A.resInProof P (y ⊞₂ z)) 1 ((R + R : ℕ) : ℝ) :=
    supportMonomialIff.2 (A.supportMonomialRes P (supportMonomialIff.1 hAddEqBy_67))
  have m₂ : StepLogCondition (A.resInProof P y ⊞₂ A.resInProof P z) 1 ((R : ℝ) + R) :=
    (supportMonomialIff.2 (A.supportMonomialRes P hy)).box one_pos (supportMonomialIff.2 (A.supportMonomialRes P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := L2Filtration.distLeMeasure m₁.existsComputableEffectiveCase m₂.existsComputableEffectiveCase
  rw [powEqMatrix, A.resIdentity_3 P, A.resIdentity_3 P, A.resIdentity_3 P, powEqMatrix] at h₂
  unfold measureRes
  constructor <;> linarith

end SupportMonomialBelowCondition

open SupportMonomialBelowCondition in
theorem primesCastNonneg (l1 : PrimesSupportMonomialCondition_4) : SupportMonomialBelowCondition := by
  intro A y z R _ xEqZero subringInProof_8 hy hz
  have hPrimesIdentity_3 := fun (P : Nat.Primes) (s : Finset (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P)) => l1 A y z R P s xEqZero subringInProof_8 hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.matrixBound_4 P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.resInProof ⟨P, τ⟩ (y ⊞₂ z)) (A.resInProof ⟨P, τ⟩ y ⊞₂ A.resInProof ⟨P, τ⟩ z) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * measureRes A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (distLeMeasureRes A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, measureRes A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.scalarColumnImage P y z)) := mul_le_mul_of_nonneg_left (hPrimesIdentity_3 P s) (by positivity)
      _ = A.dim * (8 * R * A.B.scalarColumnImage P y z) := by ring
  · calc ∑ τ ∈ s, (conePairing (A.resInProof ⟨P, τ⟩ y) (A.resInProof ⟨P, τ⟩ z) - conePairing y z)
        ≤ ∑ τ ∈ s, 2 * R * measureRes A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (distLeMeasureRes A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, measureRes A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.scalarColumnImage P y z)) := mul_le_mul_of_nonneg_left (hPrimesIdentity_3 P s) (by positivity)
      _ = A.dim * (4 * R * A.B.scalarColumnImage P y z) := by ring

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
