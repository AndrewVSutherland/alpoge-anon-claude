module
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AevalIdentityCondition
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.ArithmeticAction
public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.MulIdentity
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.Trans
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {p : ℕ} [Fact p.Prime]

theorem embeddingEqCoord (v : ZMod p) :
    linearForm p (Function.Embedding.refl ℕ) (e p 0 + v • e p 1) = fun ω => coordVar p 0 ω + v * coordVar p 1 ω := by
  rw [formEqSym, mulEqMvPolynomial]
  simp only [e, finsuppEqCoord]
  rfl

theorem valueNeZero_5 (v : ZMod p) : (e p 0 + v • e p 1 : FpSpace p) ≠ 0 := by
  intro h
  have := congrArg (fun f : FpSpace p => f 0) h
  simp [e] at this

theorem zModInfty (v : ZMod p) : IsUniformLocal fun ω => coordVar p 0 ω + v * coordVar p 1 ω := by
  rw [← embeddingEqCoord]
  exact DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (valueNeZero_5 v)

theorem coordGt_3 : IsUniformLocal (pairVariables (coordVar p 0) (coordVar p 1)) := by
  have h := DupNamespaceIsDenseTheory.finTwoArrowEquivLinearIndependent (p := p) (ι := Function.Embedding.refl ℕ) DupNamespaceIsDenseTheory.linearIndependentZMod_3
  simpa only [e, finsuppEqCoord, Function.Embedding.refl_apply] using h

theorem embeddingEqIndicatorIdentity {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (v : ZMod p) :
    OnePointMeasurableRealToNNRealTheory.natDegreeNeEval (D.B (Function.Embedding.refl ℕ)) γ (v : OnePoint (ZMod p)) =
      D.weightedFiltration γ fun ω => coordVar p 0 ω + v * coordVar p 1 ω := by
  show (D.B (Function.Embedding.refl ℕ)).F γ (e p 0 + v • e p 1) = _
  rw [D.link _ γ _ hγ (valueNeZero_5 v), embeddingEqCoord]

end ZeroFreeHalfPlane
