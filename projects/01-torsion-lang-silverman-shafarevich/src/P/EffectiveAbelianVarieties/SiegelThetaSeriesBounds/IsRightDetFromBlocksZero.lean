import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.FinsuppEquivFunOnFinite

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g} {s : PhaseSurjectiveRelBoundPhaseData g M} {c d : ℂ}

private theorem elimEqDet (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem PhaseSurjectiveRelBoundPhaseData.IsRightCondition.valueImpl (h : s.IsRightCondition c d P Q) (r : IsRightCarrier_2 g M) (e : Bool) :
    inlIsRight M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.mvPolynomialIffEval Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem PhaseSurjectiveRelBoundPhaseData.IsRightCondition.detEqUniv (h : s.IsRightCondition c d P Q) (f : IsRightCarrier g → IsRightCarrier_2 g M) :
    detInProof_9 M f P ^ 4 = c ^ (4 * (Finset.univ.filter fun i => ¬ (f i).isRight).card + 8 * (g + 2)) *
      d ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) * (of fun i => s.mvPolynomialIffEval Q (f i)).det ^ 4 := by
  obtain ⟨B, ⟨X, A, Y, Z, hB, hA, hZImpl⟩, h⟩ := h
  have e : (of fun i => inlIsRight M P (f i)) =
      of fun i j => (if (f i).isRight then d else c) * ((of fun i => s.mvPolynomialIffEval Q (f i)) * B) i j := by
    ext i j
    rw [of_apply, h (f i)]
    rfl
  have hdetImpl : B.det ^ 4 = c ^ (8 * (g + 2)) := by
    rw [hB, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul, mul_pow, hA, hZImpl]
    ring
  rw [detInProof_9, e, det_mul_column, det_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_pow,
    mul_pow, mul_pow, hdetImpl]
  ring

theorem PhaseSurjectiveRelBoundPhaseData.IsRightCondition.detLogIff (h : s.IsRightCondition c d P Q) (f : Option (Fin g) → toLexInProof (Fin g) M) :
    inrInl_10 M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) => s.mvPolynomialIffEval Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) => inlIsRight M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.mvPolynomialIffEval Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.mvPolynomialIffEval Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, inlIsRight]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, Fintype.sum_option, zero]
  rw [inrInl_10, e, det_smul, det_mul, elimEqDet, mul_pow, mul_pow, hA, Fintype.card_option, Fintype.card_fin]
  ring

theorem detEqZero_3 {f : IsRightCarrier g → IsRightCarrier_2 g M} (h : ∀ i, ¬ (f i).isRight) (P : MatrixCarrier g) :
    detInProof_9 M f P = 0 := by
  refine det_eq_zero_of_column_eq_zero (.inl (.inl true)) fun i => ?_
  simp [inlIsRight, h i]

end ExplicitAbelianVarieties
