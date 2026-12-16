module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition2
public import P.SzpiroConjecture.ManinConstantBounds.PosOfDvdOfPos

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open CountableConditionCardCondition in
theorem castNonnegPosOfDvdOfPos : CountableConditionCardCondition_2 := by
  intro C hC powLePowRight_3 dualInProof_78 hY hH hE W L M N f a hΔ hL hN hMN modularGroup_2 hf t δ hδ hinj
  push_cast
  have hC0Impl : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := modularGroup_2.2.1
  have hValueNonneg : ∀ i, δ i ∈ Gamma0 M := fun i => gamma1InGamma0Gamma0MemMem hMN (hδ i)
  have hHbound_3 := castRingHomGt_2 hE hY hH hΔ hL hM hf modularGroup_2
  have hCastRingHomIdentity_5 : ∀ τ : ℍ,
      latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a (matrixDetFinTwo N • τ)) =
      latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a τ) := fun τ => by
    rw [modularGroupFilterEq hE hM hMN hf τ]
  have hHbound_2 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a ((δ i * ρ) • τ)) =
        latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (periodicQParam a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => mulEqCountable hE hY hM hf ha (hValueNonneg i) (hValueNonneg j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have differentiableOnEqExp : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  by_cases extInProof_19 : 5 ≤ N
  · obtain ⟨w, hIsIntegralIdentity_10, hByIdentity_81, hHbound_11⟩ := powLePowRight_3 N extInProof_19
    obtain ⟨s, hs, hHbound_10⟩ := dualInProof_78 N hN
    have hbound := hC N w _ hN hIsIntegralIdentity_10 hHbound_3 (fun τ => hByIdentity_81 _ (gamma1MemMem N) τ)
      hCastRingHomIdentity_5 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * (C : ℝ) * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg hC0Impl differentiableOnEqExp
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ hNeInProof
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => hNeInProof (by rw [h])
        exact (hHbound_2 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (hHbound_10 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (hHbound_10 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((hHbound_11 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, hByIdentity_81 _ (hδ i), hByIdentity_81 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have extInProof_11 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN hHbound_3 hHbound_3 hCastRingHomIdentity_5 hCastRingHomIdentity_5 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg hC0Impl differentiableOnEqExp)
      linarith
    · intro i j hij
      exact (hHbound_2 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end Corollaries
