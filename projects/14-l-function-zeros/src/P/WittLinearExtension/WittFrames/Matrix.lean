module

public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension

namespace ArithmeticAllDegreesFormCondition_4

def matrixInProof_266 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem matrixEqOne_27 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (matrixInProof_266 α γ c).det = 1 := by
  have mulLeAdd : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixInProof_266
  rw [mulLeAdd α, mulLeAdd γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem updateRowEqMatrix_2 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixInProof_266 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixInProof_266, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [matrixInProof_266, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end ArithmeticAllDegreesFormCondition_4

theorem hruleMatrix_2 : ArithmeticAllDegreesFormCondition_4 := by
  intro hN primeCondition_23 hSB p _ _ W n ζ ξ κ hn hp hex hrule hT hU A σ _ _ _ _ Z w a α γ i χ hNeInProof hZImpl hw hlev
  rw [ArithmeticAllDegreesFormCondition_4.updateRowEqMatrix_2]
  refine primeCondition_23 hN p W n ζ ξ κ hn hp hex hrule hT (ArithmeticAllDegreesFormCondition_4.matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * χ)) a ?_ ?_ Z w hZImpl hw
  · rw [ArithmeticAllDegreesFormCondition_4.matrixEqOne_27 hNeInProof]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hrule hT hU E a α γ i χ hNeInProof hE hlev

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
