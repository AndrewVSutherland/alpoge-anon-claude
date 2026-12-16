module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.NumberFieldMvPolynomialCondition
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Derivation

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial ApplyEqIffEqSymmApplyValDivEqDivTheory AlgebraEqOfMemReplicateTheory Arithmetic.V.LastSumUnivCastSuccTheory

namespace LeibnizDivLeibnizInvTheory
variable {t : ℕ}

theorem dEqNatDegree (D : Derivation ℚ (FractionRingMvPolynomialCarrier_3 t) (FractionRingMvPolynomialCarrier_3 t))
    (hD : ∀ a, (formsImpl ℚ t).value a 0 (replicateInProof t) D ∈ (algebraMap ℚ (FractionRingMvPolynomialCarrier_3 t)).range)
    (l : Fin (t + t + 1)) : ∃ q : ℚ, D (replicateInProof t l) = algebraMap ℚ _ q * replicateInProof t l := by
  have hvalImpl : ∀ a, ∃ c : ℚ, D (unitsAlgebraMap t a : FractionRingMvPolynomialCarrier_3 t) = algebraMap ℚ _ c * unitsAlgebraMap t a := by
    intro a
    obtain ⟨c, hc⟩ := hD a
    rw [replicateInProof, valueIdentity_10] at hc
    refine ⟨c, ?_⟩
    rw [hc, mul_comm _ (D _), mul_assoc, inv_mul_cancel₀ (unitsAlgebraMap t a).ne_zero, mul_one]
  rcases lIdentity_4 l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨0, by simp [replicateInProof]⟩
  · obtain ⟨c, hc⟩ := hvalImpl a
    exact ⟨c, by simpa only [replicateInProof, consSuccAppendRightEq] using hc⟩
  · obtain ⟨c, hc⟩ := hvalImpl a
    refine ⟨-c, ?_⟩
    have h0 := (unitsAlgebraMap t a).ne_zero
    simp only [replicateInProof, consSuccAppendRightEq_2]
    rw [Derivation.leibniz_inv, hc, smul_eq_mul, map_neg]
    field_simp

theorem valueNeZero_599 (l : Fin (t + t + 1)) : replicateInProof t l ≠ 0 := by
  rcases lIdentity_4 l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [replicateInProof, (unitsAlgebraMap t _).ne_zero]

end LeibnizDivLeibnizInvTheory

open LeibnizDivLeibnizInvTheory in
theorem formsInProof_7 (t : ℕ) : (formsImpl ℚ t).DerivationValueCondition 0 (replicateInProof t) := by
  intro D hD b l
  obtain ⟨p, hp⟩ := dEqNatDegree D hD l
  obtain ⟨q, hq⟩ := dEqNatDegree D hD b
  have hb := valueNeZero_599 (t := t) b
  have key : D (replicateInProof t l / replicateInProof t b) =
      algebraMap ℚ _ (p - q) * (replicateInProof t l / replicateInProof t b) := by
    rw [Derivation.leibniz_div, hp, hq, map_sub]
    simp only [smul_eq_mul]
    field_simp
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨l, rfl⟩)

end Corollaries.LogCotangent
