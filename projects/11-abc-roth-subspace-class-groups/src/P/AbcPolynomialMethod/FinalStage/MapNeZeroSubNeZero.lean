import P.AbcPolynomialMethod.FinalStage.LinearOrderArchPlaceData

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open NumberField IsDedekindDomain

namespace ArithmeticVariantsCondition_22

theorem maxIdentity_14 {L : Type} [Field L] (v : L → ℝ) (y : L) :
    SharpInequalityReduction.maxInProof_10 v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold SharpInequalityReduction.maxInProof_10
  linarith

theorem valueEqZero_431 {L : Type} [Field L] [NumberField L] (w :
    SharpInequalityReduction.heightOneSpectrum_3 L)
    (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : SharpInequalityReduction.clsInProof_2 w q y = 0 := by
  simp [SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.sInfMatrixGt, h]

theorem abcStatementBound_8 {F : Type} [Field F] [NumberField F] (x : F) :
    AbcStatement.ht x ≤ AbcStatement.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold AbcStatement.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end ArithmeticVariantsCondition_22

open ArithmeticVariantsCondition_22 in
theorem mapNeZeroSubNeZero : ArithmeticVariantsCondition_22 := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have algebraMapInProof_146 : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw algebraMapInProof_146
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold SharpInequalityReduction.primesLog_2 at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [maxIdentity_14, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (SharpInequalityReduction.clsInProof_2 (w q) q (g (σ x))) *
      Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, SharpInequalityReduction.clsInProof_2 (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hqS
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [valueEqZero_431 _ _ (hS q hqS g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L,
      max (SharpInequalityReduction.clsInProof_2 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) = ∑ q ∈ S, ∑ g : L
          ≃ₐ[ℚ] L,
          max (SharpInequalityReduction.clsInProof_2 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hqS
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [valueEqZero_431 _ _ (hS q hqS g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L,
      (SharpInequalityReduction.clsInProof_2 (w q) q (g (σ x)) + max (SharpInequalityReduction.clsInProof_2 (w q) q (1 - g
          (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L,
        (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, SharpInequalityReduction.clsInProof_2 (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (SharpInequalityReduction.clsInProof_2 (w q) q (1 - g (σ x))) 0 *
            Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, SharpInequalityReduction.clsInProof_2 (w q) q (g (σ x)) * Real.log (q :
      ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [abcStatementBound_8 x]

end ExplicitBounds.NumberFieldAbc.SymbolBound
