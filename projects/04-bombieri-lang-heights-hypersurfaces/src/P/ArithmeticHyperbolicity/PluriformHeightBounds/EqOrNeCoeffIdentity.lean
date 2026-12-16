import P.ArithmeticHyperbolicity.PluriformHeightBounds.CoeffIdentityMemRange
import P.ArithmeticHyperbolicity.PluriformHeightBounds.IdealEqRingHom
import P.ArithmeticHyperbolicity.PluriformHeightBounds.ValuationDistinct

open KaehlerDifferential

namespace Arithmetic.BombieriLang.KaehlerDifferentialValuationLeOneTheory

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E] [Algebra k E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] {O : ValuationSubring E}

theorem coeffIdentityMemRange_4 (hk : ∀ a : k, algebraMap k E a ∈ O) {w : E} (hw : O.valuation w = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w)
    (hconj : ∀ σ : E ≃ₐ[K] E, O.valuation (σ w) ≤ 1) :
    coeffIdentity_2 k w ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) := by
  obtain ⟨θ, hθ, hNeZeroIff_2, hMatrixIdentity_14⟩ := idealEqRingHom_2 (k := k) (K := K) O hk
  have hValuePos_26 : θ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hθ]; exact one_ne_zero)
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h1 : coeffIdentity_2 k θ ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) := coeffIdentityMemRange_3 O hθ fun σ => by
    by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
    · exact Or.inl (hNeZeroIff_2 σ hσ)
    · exact Or.inr (hMatrixIdentity_14 σ hσ)
  have h2 : coeffIdentity_2 k (θ * w) ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) :=
    coeffIdentityMemRange_3 O (by rw [map_mul, hθ, hw, one_mul]) fun σ => by
      by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
      · exact Or.inl (by rw [map_mul, hNeZeroIff_2 σ hσ, hfix σ hσ])
      · refine Or.inr ?_
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le (hMatrixIdentity_14 σ hσ) (hconj σ)
  have e : coeffIdentity_2 k w = coeffIdentity_2 k (θ * w) - coeffIdentity_2 k θ := by rw [mulEqAdd_11 hValuePos_26 hw0]; abel
  rw [e]
  exact sub_mem h2 h1

theorem coeffIdentityMemRange_5 (hk : ∀ a : k, algebraMap k E a ∈ O) {y : E} (hy : O.valuation y = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) :
    coeffIdentity_2 k y ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨c, hc⟩ := logBound_8 (k := k) O hk (Finset.univ.image fun σ : E ≃ₐ[K] E => σ y)
  have hCardIdentity_9 := fun σ : E ≃ₐ[K] E => hc (σ y) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have sizedInProof_31 : ∀ σ : E ≃ₐ[K] E, σ (y - c)⁻¹ = (σ y - c)⁻¹ := fun σ => by
    rw [map_inv₀, map_sub, map_natCast]
  have hyc : O.valuation (y - c) = 1 := (hc y (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩)).1 hy.le
  have hs : O.valuation (y - c)⁻¹ = 1 := by rw [map_inv₀, hyc, inv_one]
  have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hy]; exact one_ne_zero)
  have hs0 : (y - c)⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs]; exact one_ne_zero)
  have h1 : coeffIdentity_2 k (y - c)⁻¹ ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) :=
    coeffIdentityMemRange_4 hk hs (fun σ hσ => by rw [sizedInProof_31, hfix σ hσ]) fun σ => by
      rw [sizedInProof_31]
      exact (hCardIdentity_9 σ).2.1
  have h2 : coeffIdentity_2 k ((y - c)⁻¹ * y) ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) :=
    coeffIdentityMemRange_4 hk (by rw [map_mul, hs, hy, one_mul])
      (fun σ hσ => by rw [map_mul, sizedInProof_31, hfix σ hσ]) fun σ => by
      rw [map_mul, sizedInProof_31, mul_comm]
      exact (hCardIdentity_9 σ).2.2.1
  have e : coeffIdentity_2 k y = coeffIdentity_2 k ((y - c)⁻¹ * y) - coeffIdentity_2 k (y - c)⁻¹ := by rw [mulEqAdd_11 hs0 hy0]; abel
  rw [e]
  exact sub_mem h2 h1

end Arithmetic.BombieriLang.KaehlerDifferentialValuationLeOneTheory

namespace Arithmetic.BombieriLang

open KaehlerDifferentialValuationLeOneTheory

theorem eqOrNeCoeffIdentity : CharZeroFiniteDimensionalCondition_8 := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk y hfix
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [coeffIdentity_2]
  obtain ⟨e, a, b, he, ha, hb, hvImpl⟩ := valuationDistinct_10 (K := K) O hy0
  have ha' : algebraMap K E a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : algebraMap K E b ≠ 0 := (map_ne_zero _).2 hb
  have hva : O.valuation (algebraMap K E a) ≠ 0 := (Valuation.ne_zero_iff _).2 ha'
  set w := algebraMap K E b * y ^ e / algebraMap K E a with algebraMapInProof_188
  have hw : O.valuation w = 1 := by rw [algebraMapInProof_188, map_div₀, hvImpl, div_self hva]
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have hNeZeroIff : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w := fun σ hσ => by
    rw [algebraMapInProof_188, map_div₀, map_mul, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, hfix σ hσ]
  have hDistBound_9 := coeffIdentityMemRange_5 hk hw hNeZeroIff
  have hprodImpl : algebraMap K E b * y ^ e = algebraMap K E a * w := by
    rw [algebraMapInProof_188]
    field_simp
  have hsum : coeffIdentity_2 k (algebraMap K E b) + e • coeffIdentity_2 k y = coeffIdentity_2 k (algebraMap K E a) + coeffIdentity_2 k w := by
    rw [← powEqMul_15 hy0, ← mulEqAdd_11 hb' (pow_ne_zero e hy0), hprodImpl, mulEqAdd_11 ha' hw0]
  have hmem : e • coeffIdentity_2 k y ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) := by
    have e2 : e • coeffIdentity_2 k y = coeffIdentity_2 k (algebraMap K E a) + coeffIdentity_2 k w - coeffIdentity_2 k (algebraMap K E b) := by
      rw [← hsum]; abel
    rw [e2]
    exact sub_mem (add_mem (finrankEqCoeffIdentity ⟨a, rfl⟩) hDistBound_9) (finrankEqCoeffIdentity ⟨b, rfl⟩)
  have hMatrixMembership := valuationIdentity_25 (k := k) hk he.ne'
  have he0 : (e : E) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hMatrixMembership]; exact one_ne_zero)
  have hinv : (e : E)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hMatrixMembership, inv_one])
  have e3Impl : coeffIdentity_2 k y = (e : E)⁻¹ • (e • coeffIdentity_2 k y) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ he0, one_smul]
  rw [e3Impl]
  exact smulMemMem hinv hmem

end Arithmetic.BombieriLang
