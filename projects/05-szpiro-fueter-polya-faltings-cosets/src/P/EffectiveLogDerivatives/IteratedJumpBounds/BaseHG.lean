import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveVojtaInequality.UltrafilterFrames.RankOneBracket
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

private theorem locPoly {G : ℕ → ℕ} (h : ValuationCondition G) (loc : ChainLiftValidData G LocalImpl) (normedFieldEqNorm : MvPolynomialCardCondition_13 G)
    {G' : ℕ → ℕ} (hG : ∀ b, jump G b ≤ G' b) : ArithmeticCondition_20 G' := by
  have k := WronskianSimpleTheory.locInProof_2
  have t := WronskianSimpleTheory.levelAdjoin
  have up : ∀ {i : ℕ}, i ≤ 99 → ∀ b, G^[99 ^ i] b ≤ G' b := fun hi b =>
    (h.powLeJump hi b).trans (hG b)
  have polyInProof_5 : ChainLiftValidData G^[99 ^ 0] SectionsConesFramesSeparatesData := fun _ h' => (loc _ h').1
  have fr := h.liftInProof_3 0 fun _ h' => t.frames k.le _ _ h' (polyInProof_5.at h 0).2.2.1 (polyInProof_5.at h 0).2.2.2.1 normedFieldEqNorm
  have matrixInProof_17 := h.liftInProof_3 1 fun _ h' => t.quot _ _ h' (polyInProof_5.at h 1).2.2.1 (fr.at h 1)
  have tm := h.liftInProof_3 2 fun _ h' => t.algebraMapIff _ _ h' (matrixInProof_17.at h 2)
  have rangeIdentity_3 := h.liftInProof_3 1 fun _ h' => t.field _ _ h' (polyInProof_5.at h 1).1 (polyInProof_5.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have vandermondeEqProd := h.liftInProof_3 2 fun _ h' => t.expansionInProof_3 k.sum k.count _ _ h' (polyInProof_5.at h 2).1 (polyInProof_5.at h 2).2.2.2.2.2.2.2.1
    (polyInProof_5.at h 2).2.2.2.2.2.2.2.2.2 (rangeIdentity_3.at h 2)
  exact ⟨fr _ (up (by norm_num)), tm _ (up (by norm_num)), t.impArithmeticGt k.dual k.ext _ (vandermondeEqProd _ (up (by norm_num)))⟩

theorem baseHG (locInProof_71 : JumpConditionCondition_6) : JumpConditionCondition := by
  intro A base G' hG'
  have ⟨hA, _, loc, _⟩ := base
  have normedFieldEqNorm : MvPolynomialCardCondition_13 (jump^[8] A) := locInProof_71 A base _ fun _ => le_rfl
  have hG : ∀ b, jump (jump^[8] A) b ≤ G' b := fun b => by
    have := hG' b
    rwa [Function.iterate_succ_apply'] at this
  exact locPoly (hA.valuationConditionEffectiveForm 8) (jumpInProof_4 hA loc 8) normedFieldEqNorm hG

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
