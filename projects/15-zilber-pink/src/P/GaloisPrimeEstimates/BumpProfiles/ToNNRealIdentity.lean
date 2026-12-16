module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisReductionEstimates.PrimeDigitCones.MatrixBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem PairMemDomUpperData.toNNRealIdentity_7 (w : PairMemDomUpperData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight (P : ℕ) γ) (naturalInProof_45 : IsBoundedWeight (P : ℕ) (aevalEqRange (P : ℕ) γ)) {e : MixedSampleSpace → ZMod (P : ℕ)} (he : IsUniformLocal e) :
    l.toNNReal • w.indicatorIdentity P (fun μ => aevalEqRange (P : ℕ) γ μ / l.toNNReal) e = w.resInProof_8 P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : aevalEqRange (P : ℕ) (fun μ => aevalEqRange (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • aevalEqRange (P : ℕ) γ := by
    funext μ
    unfold aevalEqRange
    by_cases h : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold PairMemDomUpperData.indicatorIdentity PairMemDomUpperData.resInProof_8
  rw [hcc, (w.digits P).smul naturalInProof_45 he, (w.core P).isometryDistEqEq, smul_smul, mul_inv_cancel₀ hl', one_smul,
    IndicatorIdentitySubmoduleZModLink.matrixBound_40 (w.digits P) (by omega) hIooIdentity hγ naturalInProof_45 he]

end ZeroFreeHalfPlane
