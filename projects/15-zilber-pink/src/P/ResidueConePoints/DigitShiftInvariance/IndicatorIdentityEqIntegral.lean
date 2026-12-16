module
public import P.ResidueConePoints.DigitShiftInvariance.DistLeLog
public import P.ResidueConePoints.DigitShiftInvariance.MeasureEqIco
public import P.PrimeDigitModels.DigitModelConstruction.MeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.HeadConsFlatTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)

theorem matrixEqZero_120 {e₁ e₂ : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e₁ e₂)) (c : ZMod p)
    {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    conePairing (D.weightedFiltration γ fun ω => e₁ ω + c * e₂ ω) (D.weightedFiltration γ' e₂) = 0 := by
  obtain ⟨B, -, hl⟩ := HalfLeSelfIcoTheory.zModEqIndicatorIdentity D he
  have h := OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_4 B hγ hγ' (c : OnePoint (ZMod p)) OnePoint.infty
  rw [(hl γ hγ).1, (hl γ' hγ').2] at h
  rw [h]
  simp

theorem zModInfty {e₁ e₂ : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e₁ e₂)) (c : ZMod p) :
    IsUniformLocal (pairVariables (fun ω => e₁ ω + c * e₂ ω) e₂) :=
  he.addGt fun x => c * x

theorem matrixEqIntegral_7 {e₁ e₂ : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e₁ e₂)) (c : ZMod p)
    {γ γ' bsInProof_2 : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (zMod_281 : IsBoundedWeight p bsInProof_2) :
    conePairing (D.weightedFiltration γ fun ω => e₁ ω + c * e₂ ω)
             ((D.weightedFiltration γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.weightedFiltration bsInProof_2 e₂) =
      ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  have hu := zModInfty he c
  obtain ⟨K, hK, hmem, -, -⟩ := D.flat hu.finTwoArrowEquivFinCasesGt
  have h1 := hmem γ 0 hγ
  have h2 := hmem γ' 0 hγ'
  have h3 := hmem bsInProof_2 1 zMod_281
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3
  rw [hK.add _ h2 _ h3 _ h1, D.lowIdentity hγ hγ' hu.computableGt, matrixEqZero_120 D he c hγ zMod_281, add_zero]

theorem indicatorIdentityEqIntegral_2 {e₁ e₂ : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e₁ e₂)) (c : ZMod p)
    {γ' bsInProof_2 : ℝ → ℝ≥0} (hγ' : IsBoundedWeight p γ') (zMod_281 : IsBoundedWeight p bsInProof_2) :
    radius ((D.weightedFiltration γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.weightedFiltration bsInProof_2 e₂) ^ 2 =
      ∫ μ, (γ' μ : ℝ) ^ 2 ∂D.m + ∫ μ, (bsInProof_2 μ : ℝ) ^ 2 ∂D.m := by
  have hu := zModInfty he c
  rw [powEqMatrix, ← matrixEqPow, ← matrixEqPow, D.lowIdentity hγ' hγ' hu.computableGt, D.lowIdentity zMod_281 zMod_281 hu.snd,
    matrixEqZero_120 D he c hγ' zMod_281]
  simp only [sq, mul_zero, add_zero]

end ZeroFreeHalfPlane.HeadConsFlatTheory
