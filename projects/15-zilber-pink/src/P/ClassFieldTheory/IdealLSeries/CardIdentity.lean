import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.HeightOneSpectrum
import P.ClassFieldTheory.IdealLSeries.FiniteUnivEqCard2

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField L] [IsGalois K L] in
private theorem existsHeightOneSpectrumAsIdeal (v : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨Q, hQ, (Ideal.over_def Q v.asIdeal).symm⟩

private theorem normLtOne_2 (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :
    ∃ σ' : Gal(L/K), IsArithFrobAt (𝓞 K) σ' Q := by
  have := hQ
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q

open scoped Classical in
private theorem inertiaIdentity (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (hk : 1 ≤ k) (Q : Ideal (𝓞 L))
    (isMaximalInProof_12 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) (σ' : Gal(L/K))
    (hσ' : IsArithFrobAt (𝓞 K) σ' Q) :
    submonoidDepStarRingEnd hr σ v k = if σ⁻¹ * σ' ^ k ∈ Q.inertia Gal(L/K) then
      (Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) : ℂ) else 0 := by
  have := isMaximalInProof_12
  have hc : ∀ ψ : Gal(L/K) →* ℂˣ, (galInProof hr ψ).toFun v.asIdeal =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ' : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← hQ]
    exact (hr K L ψ).choose_spec.1 Q σ' hσ'
  unfold submonoidDepStarRingEnd submonoidDep
  rw [← finiteUnivEqCard_3 hab (Q.inertia Gal(L/K)) (σ⁻¹ * σ' ^ k)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [hc ψ, starRingEndIdentity_9]
  split_ifs with h
  · simp [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [zero_pow (by omega), mul_zero]

theorem vNotMem {v : HeightOneSpectrum (𝓞 K)} (hvImpl : v ∈ heightOneSpectrum_15 K L)
    (τ : Gal(L/K)) : v ∉ heightOneSpectrum_4 τ := by
  rintro ⟨Q, isMaximalInProof_12, hQ, hI, -⟩
  exact hvImpl Q isMaximalInProof_12 hQ hI

open scoped Classical in
theorem galIdentity_5 (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (hvImpl : v ∉ heightOneSpectrum_15 K L) :
    submonoidDepStarRingEnd hr σ v k =
      if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then (Nat.card Gal(L/K) : ℂ) else 0 := by
  obtain ⟨Q, isMaximalInProof_12, hQ, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
      Q.inertia Gal(L/K) = ⊥ := by
    by_contra hNeInProof
    push Not at hNeInProof
    exact hvImpl fun Q hm hu => hNeInProof Q hm hu
  obtain ⟨σ', hσ'⟩ := normLtOne_2 (K := K) Q isMaximalInProof_12
  rw [inertiaIdentity hr hab σ v k hk Q isMaximalInProof_12 hQ σ' hσ', hI]
  have hcard : Nat.card (Gal(L/K) ⧸ (⊥ : Subgroup Gal(L/K))) = Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card, Subgroup.index_bot]
  rw [hcard]
  have key : σ⁻¹ * σ' ^ k ∈ (⊥ : Subgroup Gal(L/K)) ↔
      ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ := by
    rw [Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro h
      exact ⟨σ', h.symm, Q, isMaximalInProof_12, hQ, hI, hσ'⟩
    · rintro ⟨τ, hτ, Q', hMvPolynomialIdentity_31, hQ', hI', hAlgebraMapIdentity_16⟩
      have := isMaximalInProof_12
      have := hMvPolynomialIdentity_31
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
      have : Q'.LiesOver v.asIdeal := ⟨hQ'.symm⟩
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q Q' Gal(L/K)
      have h1 := hσ'.conj g
      rw [hg, hab g σ', mul_assoc, mul_inv_cancel, mul_one] at h1
      have h2 := hAlgebraMapIdentity_16.mul_inv_mem_inertia h1
      rw [hI', Subgroup.mem_bot, mul_inv_eq_one] at h2
      subst h2
      exact hτ.symm
  simp only [key]

theorem cardIdentity_114 (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (hvImpl : v ∈ heightOneSpectrum_15 K L) :
    (submonoidDepStarRingEnd hr σ v k).im = 0 ∧ 0 ≤ (submonoidDepStarRingEnd hr σ v k).re ∧
      (submonoidDepStarRingEnd hr σ v k).re ≤ (Nat.card Gal(L/K) : ℝ) / 2 := by
  obtain ⟨Q, isMaximalInProof_12, hQ⟩ := existsHeightOneSpectrumAsIdeal (L := L) v
  obtain ⟨σ', hσ'⟩ := normLtOne_2 (K := K) Q isMaximalInProof_12
  have hNeInProof := hvImpl Q isMaximalInProof_12 hQ
  rw [inertiaIdentity hr hab σ v k hk Q isMaximalInProof_12 hQ σ' hσ']
  have hmul : Nat.card (Q.inertia Gal(L/K)) * Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) =
      Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index _
  have h2 : 2 ≤ Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hNeInProof
  split_ifs
  · refine ⟨Complex.natCast_im _, by simp, ?_⟩
    rw [Complex.natCast_re, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) * 2 ≤ Nat.card Gal(L/K) := by
      rw [← hmul]
      nlinarith [h2]
    exact_mod_cast this
  · simp
    positivity

end

end IicPrimeCardCondition
end DeductionImpl
