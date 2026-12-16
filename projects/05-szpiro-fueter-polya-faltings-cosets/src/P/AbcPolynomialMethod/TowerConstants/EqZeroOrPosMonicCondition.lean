import P.AbcPolynomialMethod.TowerConstants.MonicConditionBelowCondition
import P.NumberFieldHouses.CandidateOrderBounds.BlockSize
import P.AbcPolynomialMethod.AbcNullCertificates.ComputableFactorial
import P.EffectiveVojtaInequality.RestrictionOfScalars.BlockSize2

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms

namespace CardConditionCondition_24

private lemma powLeBlockSize_3 (k : ℕ) : 32 * (k + 1) ^ 2 ≤ blockSize k := by
  unfold blockSize
  have h : 0 < primitiveElementConstant k := by unfold primitiveElementConstant; positivity
  calc 32 * (k + 1) ^ 2 = 32 * (k + 1) ^ 2 * 1 := (mul_one _).symm
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := Nat.mul_le_mul_left _ (by omega)

private lemma addLeBlockSize_2 {c d m k : ℕ} (hc : c ≤ k) (hd : d + 1 ≤ k) (hm : m + 1 ≤ k) :
    c * (d + 1) + m + 1 ≤ blockSize k := by
  have h1 : c * (d + 1) ≤ k * k := Nat.mul_le_mul hc hd
  have h2 := powLeBlockSize_3 k
  nlinarith

end CardConditionCondition_24

open CardConditionCondition_24 in
theorem eqZeroOrPosMonicCondition : CardConditionCondition_24 := by
  intro B hB d q t hq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurdFinrankPos _ _ _
  obtain ⟨-, h2, -, h4, h5, -, -, -, -⟩ :=
    maxCandidateOrderUnfold (MonicCondition.arithmeticMonicCondition q) (monicConditionMonicCondition q t) (monicConditionFactorial q t) d q t hd hq
  have hcard : Fintype.card (BinaryForms.IhCases (maxCandidateOrder q t)) = maxCandidateOrder q t ^ 2 + 10 := by simp; ring
  change Fintype.card (BinaryForms.IhCases (maxCandidateOrder q t)) ≤ arithmeticAllDegreesForm_5 d q t at h2
  change d + 1 ≤ arithmeticAllDegreesForm_5 d q t at h4
  change monicConditionMonicCondition q t + 1 ≤ arithmeticAllDegreesForm_5 d q t at h5
  have ha : maxMaxCandidateOrder_2 d q t ≤ blockSize (arithmeticAllDegreesForm_5 d q t) := addLeBlockSize_2 (hcard ▸ h2) h4 h5
  have hda : ∀ c : ℕ, c ≤ maxCandidateOrder q t ^ 2 + 10 → c * d ≤ maxMaxCandidateOrder_2 d q t := fun c hc => by
    unfold maxMaxCandidateOrder_2; nlinarith
  refine linearIndependentIdentity arithmeticInProof_8 arithmeticInProof_48 WittVectorWeights.arithmeticInProof_39 hfdefWittVector (MonicCondition.arithmeticMonicCondition q) (monicConditionMonicCondition q t) (monicConditionFactorial q t) d q t
    _ _ hd hq (MonicCondition.factorialInProof_40 q _) ?_
  change NumberFieldFinrankCondition_11 d (BinaryForms.IhCases (maxCandidateOrder q t)) (Fin 5) (monicConditionMonicCondition q t + 1) (d + 1) (arithmeticAllDegreesForm_5 d q t)
    (B (maxMaxCandidateOrder_2 d q t) (blockSize (arithmeticAllDegreesForm_5 d q t)))
    ((B (maxMaxCandidateOrder_2 d q t) (blockSize (arithmeticAllDegreesForm_5 d q t)) + 1) * blockSize (arithmeticAllDegreesForm_5 d q t))
  exact blockSizeInProof.2 d _ _ _ _ _ _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact hda _ le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hda 5 (by omega))
      (by rw [Fintype.card_unit]; unfold maxMaxCandidateOrder_2; omega) (Nat.succ_pos _)
      (by unfold maxMaxCandidateOrder_2; omega) (by unfold maxMaxCandidateOrder_2; nlinarith) ha)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
