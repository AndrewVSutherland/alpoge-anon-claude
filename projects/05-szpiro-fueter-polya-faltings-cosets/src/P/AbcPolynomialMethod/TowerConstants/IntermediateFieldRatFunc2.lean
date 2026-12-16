import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition2
import P.AbcPolynomialMethod.AbcNullCertificates.ComputableCondition2
import P.AbcPolynomialMethod.AbcNullCertificates.Arithmetic2
import P.NumberFieldHouses.IdealNormBounds.Arithmetic
import P.EffectiveVojtaInequality.RestrictionOfScalars.BlockSize2

namespace Arithmetic.TowerConstantsImpl
open E modularFormCard

theorem intermediateFieldRatFunc : AbcStatementRelativeInequalityAt_5 := by
  intro B hB d t
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPolynomialEqZero_2 _ _
  refine linearIndependentIdentity F.arithmeticInProof_18 F.arithmeticInProof_48 A.arithmeticInProof_39 MonicCondition.submoduleInProof_50 _ _ d t _ _ hd (MonicCondition.arithmeticInProof_153 (lamIdentity MonicCondition.submoduleInProof_50 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 MonicCondition.submoduleInProof_50 (lamIdentity MonicCondition.submoduleInProof_50 d t) (MonicCondition.inlInProof_6 (lamIdentity MonicCondition.submoduleInProof_50 d t))
    (MonicCondition.inlInProof_18 (lamIdentity MonicCondition.submoduleInProof_50 d t)) hd (unfoldLe d t)
  have hcard : Fintype.card (LtImpl (lamIdentityMatrix d t)) = 17 + 3 * lamIdentityMatrix d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ cNePolynomial d t := fun c hc =>
    le_trans (Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))) (le_max_left _ _)
  show NumberFieldFinrankCondition_11 d (LtImpl (lamIdentityMatrix d t)) (Fin 7) (MonicCondition.inlInProof_6 (lamIdentity MonicCondition.submoduleInProof_50 d t) + 1) (d + 1)
    (powEqMul d (lamIdentityMatrix d t) MonicCondition.submoduleInProof_50 (lamIdentity MonicCondition.submoduleInProof_50 d t) (MonicCondition.inlInProof_6 (lamIdentity MonicCondition.submoduleInProof_50 d t)) (MonicCondition.inlInProof_18 (lamIdentity MonicCondition.submoduleInProof_50 d t)))
    (B (cNePolynomial d t) (blockSize (powEqMul d (lamIdentityMatrix d t) MonicCondition.submoduleInProof_50 (lamIdentity MonicCondition.submoduleInProof_50 d t) (MonicCondition.inlInProof_6 (lamIdentity MonicCondition.submoduleInProof_50 d t))
      (MonicCondition.inlInProof_18 (lamIdentity MonicCondition.submoduleInProof_50 d t)))))
    ((B (cNePolynomial d t) (blockSize (powEqMul d (lamIdentityMatrix d t) MonicCondition.submoduleInProof_50 (lamIdentity MonicCondition.submoduleInProof_50 d t) (MonicCondition.inlInProof_6 (lamIdentity MonicCondition.submoduleInProof_50 d t))
      (MonicCondition.inlInProof_18 (lamIdentity MonicCondition.submoduleInProof_50 d t)))) + 1) *
      blockSize (powEqMul d (lamIdentityMatrix d t) MonicCondition.submoduleInProof_50 (lamIdentity MonicCondition.submoduleInProof_50 d t) (MonicCondition.inlInProof_6 (lamIdentity MonicCondition.submoduleInProof_50 d t)) (MonicCondition.inlInProof_18 (lamIdentity MonicCondition.submoduleInProof_50 d t))))
  generalize powEqMul d (lamIdentityMatrix d t) MonicCondition.submoduleInProof_50 (lamIdentity MonicCondition.submoduleInProof_50 d t) (MonicCondition.inlInProof_6 (lamIdentity MonicCondition.submoduleInProof_50 d t)) (MonicCondition.inlInProof_18 (lamIdentity MonicCondition.submoduleInProof_50 d t)) = k
    at h1 h2 h3 h4 ⊢
  have hs := blockSizeInProof.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  have hle : cNePolynomial d t ≤ blockSize k := by
    refine max_le ?_ (h4.trans hkkImpl)
    rw [← hcard]
    calc Fintype.card (LtImpl (lamIdentityMatrix d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ blockSize k := hs
  exact blockSizeInProof.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (cNePolynomial d t) (blockSize k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_max_left _ _)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _))
      (Nat.succ_pos _) (le_max_right _ _) (le_trans (by omega) (hmul 2 (by norm_num))) hle)

end Arithmetic.TowerConstantsImpl
