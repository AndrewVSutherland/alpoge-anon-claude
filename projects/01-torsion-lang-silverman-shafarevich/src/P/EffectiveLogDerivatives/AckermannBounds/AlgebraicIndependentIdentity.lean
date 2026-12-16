import P.EffectiveAbelianVarieties.ThetaNullHeights.ArithmeticCondition
import P.VojtaSharpForm.GermDepthBounds.AdjoinRange
import P.EffectiveVojtaInequality.HeightBounds.HzeroSingle
import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos
import P.EffectiveVojtaInequality.ModelProximityRelations.LeadGcongr
import P.EffectiveVojtaInequality.ModelProximityRelations.HGGLead
import P.EffectiveLogDerivatives.TangentVectorBounds.HcardCard
import P.EffectiveLogDerivatives.AckermannBounds.HconstJump
import P.EffectiveLogDerivatives.AckermannBounds.HcardInl

namespace Arithmetic.AckermannBounds.TwoPosCastLeTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.AckermannBounds.PairFilterLogUpdateCommData

theorem impPowLePowRight {e e' : ℕ → ℕ} (h : MvPolynomialCardCondition_7 e e) (le : ∀ g, e g ≤ e' g) : MvPolynomialCardCondition_7 e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem towerLeAck_2 {K : ℕ → ℕ} (h : ValuationCondition K) (g : ℕ) : V.SharpForm.towerInProof_2 g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.mulLeMax (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.powBoundInProof_54 g))
    (by omega)) (h.derivIdealSheafIterate_pow_le (h.add_memInProof (h.bLePow 2 g) (xLePow_5 h (by omega) le_rfl))
      (xLePow_5 h (by omega) (by omega)))
  h.up (h.powLeExp (h.powLeExp (h.powLeExp (h.powLeExp (h.powLeExp a))))) (by omega)

theorem powGt_10 {K : ℕ → ℕ} (h : ValuationCondition K) : mvPolynomialMatrix.MvPolynomialCardCondition_24 K^[99 ^ 2] :=
  mvPolynomialMatrix.hcardCard _ _ (h.liftInProof_6 1 fun _ => le_rfl) (finrankFinrankPos_3 _ _ (h.liftInProof_6 0 fun _ => le_rfl))
    (impPowLePowRight V.SharpForm.towerCondition.1 (towerLeAck_2 h))

theorem algebraicIndependentIdentity {K : ℕ → ℕ} (h : ValuationCondition K) : ArithmeticCondition_69 (jump K) :=
  Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.blocksQuot Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.hcardInl V.valuationInProof.hzeroSingle _ _
    (h.liftInProof_6 2 fun b => h.powLeJump (by norm_num) b) (powGt_10 h)
    (HeightBounds.leadGcongr _ _ (h.liftInProof_6 1 fun _ => le_rfl))
    (HeightBounds.hGGLead _ _ (h.liftInProof_6 1 fun _ => le_rfl))

end Arithmetic.AckermannBounds.TwoPosCastLeTheory
