module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.DigitExpansions.UnfoldEqOrLtLe
import P.GaloisReductionEstimates.UniformModularVariables.DistLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Core
variable {P : Nat.Primes} [Fact (P : ℕ).Prime] {W : ResidueGaussianGeometry (P : ℕ)} [W.IsDense] {D : PrimeDigitModel W}
  (IsSymmSubCondition : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ}

theorem distLeCard_4 (w : PairMemDomUpperData L) {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : σ → MixedSampleSpace → 𝓞 L}
    (hV : ∀ α, Loc (V α)) {τ' : ℝ} (isSymmInProof_32 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : w.SubmoduleCondition_2 P n τ' E V) :
    dist (Cone.lNeCard IsSymmSubCondition n A fun o α => E α o) (projFixedByStabilizer (fun o α => V α o) (Cone.lNeCard IsSymmSubCondition n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * toFunToLex (2 * τ') (n * Real.log ((P : ℕ) : ℝ)) :=
  distLeCard_3 IsSymmSubCondition hA hLamBound_3 hE.1 (Loc.productSubmodules hV) (f := fun α z => w.fractionRingAlgebraMap P n (z α)) isSymmInProof_32 hτ₁ fun α => hE.2 α

end Core

theorem algebraMapLePow (w : PairMemDomUpperData L) {S G : ℝ} (hS : 100 ≤ S) (hc : w.algebraMapInProof ≤ S) (hG : 1 ≤ G)
    (differentiableOnEqExp : Real.log G ≤ S) {N : ℕ} (hN : (N : ℝ) ≤ 2 * S ^ 20) :
    400 * w.algebraMapInProof * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 :=
  by
  have hS0 : 0 < S := by linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have hl2Impl : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  have hX : 0 ≤ (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) := by positivity
  calc 400 * w.algebraMapInProof * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      = 400 * w.algebraMapInProof * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) := by ring
    _ ≤ 400 * S * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ 400 * S * ((2 * S ^ 20) * (2 * S ^ 3) * (2 * S)) := by gcongr
    _ = 3200 * S ^ 25 := by ring
    _ ≤ S ^ 5 * S ^ 25 := by
        gcongr
        calc (3200 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ S ^ 5 := by gcongr
    _ = S ^ 30 := by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl
