module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AddLeMatrix
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem coneBound {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q b) (hc : w.algebraMapInProof ≤ sc.T) (lab_2 : w.AtTopMeasureCondition sc β hLogBound_2 a) (s : ℝ≥0) {Z X : MixedSampleSpace → expIdentity w.D q}
    {U₀ : MixedSampleSpace → expIdentity w.D hLogBound_2} (hZU : IsUniformLocal (pairVariables Z U₀)) (hX : IsUniformLocal X) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (hAddDistinct : eventProbability (fun o => w.submoduleInProof_5 β X o ≠ w.submoduleInProof_5 β Z o + w.submoduleInProof_5 β U₀ o) ≤ τ₀) :
    s * rangeIoi sc.n b a - 10000 * s * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (s • lab_2.Y U₀ ⊞₂ s • entropyFiltration w.W Z) := by
  rw [← ZeroSmulMetricSpaceTheory.boxIdentity, ZeroSmulMetricSpaceTheory.matrixIdentity_2]
  have key := w.addLeMatrix_2 J hc lab_2 hZU hX isSymmInProof_32 hAddDistinct
  have hφ : 0 ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.valuePos.le hφ)
  calc (s : ℝ) * rangeIoi sc.n b a - 10000 * s * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (rangeIoi sc.n b a - 1000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * conePairing (J.Y X) (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) := mul_le_mul_of_nonneg_left key s.2

end ZeroFreeHalfPlane.Field.QuantitativeImpl
