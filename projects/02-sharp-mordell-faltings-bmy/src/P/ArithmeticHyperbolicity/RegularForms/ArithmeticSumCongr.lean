import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace arithmeticSumCongr

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem differentialEqAevalAeval {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : DetIdentityCondition D' z)
    (E : Derivation L K K) (w : K) : E w = ∑ l, D' l w * E (z l) := by
  have := congrArg E.liftKaehlerDifferential (h.2 w)
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using this

theorem evalIdentity_15 {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : DetIdentityCondition D' z)
    (D : Fin n → Derivation L K K) (v : Fin n → K) : adjugateEqPerm D v = adjugateEqPerm D z * adjugateEqPerm D' v := by
  unfold adjugateEqPerm
  rw [← Matrix.det_mul]
  congr 1
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [differentialEqAevalAeval h (D a) (v i)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem consEqSuccAbove {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    adjugateEqPerm D (Fin.cons r y) =
      ∑ k : Fin (p + 1), (-1) ^ (k : ℕ) * D k r * adjugateEqPerm (D ∘ k.succAbove) y := by
  unfold adjugateEqPerm
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

theorem consEqSuccAbove_3 {p t : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K)
    (y : Fin t → Fin p → K) (r : K) :
    consInProof_2 D c y r = ∑ k : Fin (p + 1),
      (-1) ^ (k : ℕ) * D k r * ∑ a, c a * adjugateEqPerm (D ∘ k.succAbove) (y a) := by
  unfold consInProof_2
  simp_rw [consEqSuccAbove, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end arithmeticSumCongr

theorem arithmeticSumCongr : ArithmeticCondition_463 := by
  intro hVolumeBound L K _ _ _ _ p t D c y r
  refine ⟨fun t' c' y' hf => ?_, fun D' z hD => ⟨?_, ?_, ?_⟩⟩
  · rw [Arithmetic.RegularForms.arithmeticSumCongr.consEqSuccAbove_3, Arithmetic.RegularForms.arithmeticSumCongr.consEqSuccAbove_3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [((hVolumeBound L K p).2 t t' c y c' y').1 hf (D ∘ k.succAbove)]
  · have hz : ∀ l, consInProof_2 D' c y (z l) =
        (-1) ^ (l : ℕ) * ∑ a, c a * adjugateEqPerm (D' ∘ l.succAbove) (y a) := by
      intro l
      rw [Arithmetic.RegularForms.arithmeticSumCongr.consEqSuccAbove_3, Finset.sum_eq_single l]
      · simp [hD.1 l l]
      · intro k _ hk
        simp [hD.1 k l, hk]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [Arithmetic.RegularForms.arithmeticSumCongr.consEqSuccAbove_3]
    simp_rw [hz]
    exact Finset.sum_congr rfl fun l _ => by ring
  · unfold consInProof_2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Arithmetic.RegularForms.arithmeticSumCongr.evalIdentity_15 hD D (Fin.cons r (y a))]
    ring
  · unfold srcStrictBound
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Arithmetic.RegularForms.arithmeticSumCongr.evalIdentity_15 hD D (Fin.cons (c a) (y a))]

end Arithmetic.RegularForms
