module
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.ResidueBoxProfiles.SqrtDistanceBounds.AddLeMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable (w : PairMemDomUpperData)

theorem coneBound {sc : UltrafilterTendstoAtTopRepData} {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2] {b a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q b)
    (lab_2 : w.AtTopMeasureCondition sc hLogBound_2 a) (s : ℝ≥0) {Z X : MixedSampleSpace → ZMod q} {U₀ : MixedSampleSpace → ZMod hLogBound_2} (hZU : IsUniformLocal (pairVariables Z U₀))
    (hX : IsUniformLocal X) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4) (hAddDistinct : eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm Z ω + lieLeNorm U₀ ω) ≤ τ₀) :
    s * rangeIoi sc.n b a - 10000 * s * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (s • lab_2.Y U₀ ⊞₂ s • entropyFiltration w.A.toGaussianGeometry Z) := by
  rw [← ZeroSmulMetricSpaceTheory.boxIdentity, ZeroSmulMetricSpaceTheory.matrixIdentity_2]
  have key := w.addLeMatrix_2 J lab_2 hZU hX isSymmInProof_32 hAddDistinct
  have hφ : 0 ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.valuePos.le hφ)
  calc (s : ℝ) * rangeIoi sc.n b a - 10000 * s * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (rangeIoi sc.n b a - 1000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * conePairing (J.Y X) (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) := mul_le_mul_of_nonneg_left key s.2

end ZeroFreeHalfPlane
