module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MeasureTheory Matrix

variable {g : ℕ}

private def toFunIdealQuotient (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun idealQuotient := (fun j => (idealQuotient.1 j : ℂ)) + τ *ᵥ fun j => (idealQuotient.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma idealQuotientIdentity_2 (τ : Matrix (Fin g) (Fin g) ℂ)
    (idealQuotient : (Fin g → ℝ) × (Fin g → ℝ)) :
    toFunIdealQuotient τ idealQuotient = (fun j => (idealQuotient.1 j : ℂ)) + τ *ᵥ fun j => (idealQuotient.2 j : ℂ) :=
  rfl

private lemma matrixMulVecGt_2 (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma injectiveInProof_118 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    Function.Injective (toFunIdealQuotient τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have himImpl : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [idealQuotientIdentity_2, matrixMulVecGt_2] using this
    simp [himImpl] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [idealQuotientIdentity_2, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma surjectiveInProof_22 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    Function.Surjective (toFunIdealQuotient τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (injectiveInProof_118 hτ)

private lemma subMembership_33 (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    toFunIdealQuotient τ (x, y) - matrixMulVec_2 τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ icoMatrix τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [matrixMulVec_2, idealQuotientIdentity_2, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma subMembership_35 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {M : ℕ}
    (hM : 0 < M) (z : Fin g → ℂ) :
    ∃ p q : Fin g → ℤ, z - matrixMulVec_2 τ M p q ∈ icoMatrix τ M := by
  obtain ⟨⟨x, y⟩, rfl⟩ := surjectiveInProof_22 hτ z
  exact ⟨_, _, subMembership_33 τ hM x y⟩

private lemma cIdentity_69 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {M : ℕ}
    (hM : 0 < M) {H : (Fin g → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hper : ∀ z p q, H (z + matrixMulVec_2 τ M p q) = H z) : ∃ c, ∀ z, H z = c := by
  have hK : IsCompact (toFunIdealQuotient τ ''
      (Set.Icc 0 (fun _ => (M : ℝ)) ×ˢ Set.Icc 0 (fun _ => (M : ℝ)))) :=
    (isCompact_Icc.prod isCompact_Icc).image (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH.continuous.continuousOn
  refine hH.exists_const_forall_eq_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩)
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, q, a, b, hab, he⟩ := subMembership_35 hτ hM z
  have hz : H z = H (z - matrixMulVec_2 τ M p q) := by
    rw [← hper (z - matrixMulVec_2 τ M p q) p q, sub_add_cancel]
  rw [hz]
  refine hC _ ⟨(a, b), ⟨⟨fun j => (hab j).1.1, fun j => (hab j).1.2.le⟩,
    ⟨fun j => (hab j).2.1, fun j => (hab j).2.2.le⟩⟩, ?_⟩
  rw [he]
  rfl

private lemma addIdentity_1155 {P Q H : (Fin g → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hAevalGtElim : ∀ᵐ z, Q z ≠ 0) (hMulIdentity_218 : ∀ z, P z = H z * Q z) (v : Fin g → ℂ)
    (hper : ∀ᵐ z, P (z + v) * Q z = P z * Q (z + v)) (z : Fin g → ℂ) : H (z + v) = H z := by
  have hshift : ∀ᵐ z, Q (z + v) ≠ 0 := by
    have h0 : volume {z : Fin g → ℂ | Q z = 0} = 0 := by
      rw [ae_iff] at hAevalGtElim
      simpa using hAevalGtElim
    rw [ae_iff]
    have : {z : Fin g → ℂ | ¬Q (z + v) ≠ 0} = (fun z => z + v) ⁻¹' {z | Q z = 0} := by
      ext z
      simp
    rw [this, measure_preimage_add_right]
    exact h0
  have hae : ∀ᵐ z, H (z + v) = H z := by
    filter_upwards [hAevalGtElim, hshift, hper] with z h1 h2 h3
    rw [hMulIdentity_218, hMulIdentity_218 z] at h3
    have h4 : (H (z + v) - H z) * (Q (z + v) * Q z) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · exact absurd h5 (mul_ne_zero h2 h1)
  have hcont : Continuous fun z => H (z + v) :=
    hH.continuous.comp (continuous_id.add continuous_const)
  exact congrFun ((hcont.ae_eq_iff_eq volume hH.continuous).1 hae) z

theorem hquotCIdentity : ArithmeticAbelianHeightsCondition_79 := by
  intro hsq hquot g M hM L _ _ F _ _ ρ s τ' σ ε m hτ hε hkerImpl hsep hreg
  obtain ⟨P, Q, hP, hQ, hAevalGtElim, hae, hper, hint⟩ :=
    hquot g M hM L F ρ s τ' σ ε m hτ hε hkerImpl hsep hreg
  obtain ⟨H, hH, hMulIdentity_218⟩ := hsq g P Q hP hQ hAevalGtElim hint
  obtain ⟨c, hc⟩ := cIdentity_69 hτ hM hH fun z p q =>
    addIdentity_1155 hH hAevalGtElim hMulIdentity_218 _ (hper p q) z
  refine ⟨c, ?_⟩
  filter_upwards [hae, hAevalGtElim] with z h1 h2
  rw [h1, hMulIdentity_218 z, mul_div_assoc, div_self h2, mul_one, hc]

end Arithmetic.AbelianHeights
