module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.PrimeMaxCondition
import all P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

@[expose] public section

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

theorem depSingleLeSum_2 : PrimeMaxCondition_3 := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    change max N₁ (maxInProof_25 S ((N₁ + 1) * N₁)) < p at hp
    change ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ max N₁ (maxInProof_25 S ((N₁ + 1) * N₁)) ∧ _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Impl : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimIdentity_18 hl2Impl hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Impl, hS'⟩ := FinsuppWeightTheory.updateLeS h0 hl2Impl hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := ih ((N₁ + 1) * N₁) p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Impl hS' hQ'
      hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Impl h, h2]
    exact idealDepBound_2 hD (depMemIdealDep hle hb)

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
