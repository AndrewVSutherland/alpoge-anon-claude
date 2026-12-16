import P.PadicFrobeniusMethod.FrobeniusEigenvalues.ColDiagonal
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubSmulEqNegOfAddEqZeroRight
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Polynomial PureShimura.L
section
variable {n : ℕ} {Lt : LieLattice n} {F : Type} [Field F] [CharZero F] {h : MatrixMvPolynomialCondition n F}
theorem addIff_50 (n : ℕ) : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 n) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d :=
  ⟨8 ^ 4 ^ n, PureShimuraBounds.EvalMatrixSingleCondition.aevalIff_12 n⟩
theorem iffMatrixSubring (n : ℕ) : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 n) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ (Lt : LieLattice n) (F : Type) [Field F] [CharZero F] h, (isKillingDistinct Lt ℚ).det ≠ 0 → AevalCharZeroCondition Lt h → ∃ h', AevalCharZeroCondition Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := addIff_50 n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, hUNotMemP, e⟩ := z.valuationEqOne_4
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (matrixRange hUNotMemP).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have e3Impl : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => aEqB_38 hUNotMemP fun a' => by
    have := (matrixIffElim hUNotMemP e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((matrixIffElim hUNotMemP (mulEqDiagonal_7 e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.arithmeticEqMvPolynomial, e, e, matrixMapSmulEq, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, matrixMapSmulEq, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := ChevalleyGroups.Jm.valuationBound_6 (L := Lt) (detNeZero_4 u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 hUNotMemP x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, e3Impl, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', aEqB_38 hUNotMemP fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, aevalEqSub, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (matrixRange hUNotMemP).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (matrixIffElim hUNotMemP e1 i x).1 a d m ▸ b d
  · have t1 := matrixIffElim hUNotMemP (mulEqDiagonal_7 e) 0 x
    have t2 := matrixIffElim hUNotMemP e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : LieLattice n} {h : MatrixMvPolynomialCondition n ℚ_[l]}
variable {e : Fin n → ℤ} {v : MatrixMvPolynomialCondition n ℚ_[l]} {κ κ' : FlipCondition n ℚ_[l]}
end
end PureShimura.PadicFrobenius
