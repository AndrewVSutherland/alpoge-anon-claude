import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnIdentity
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubmoduleMatrix
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubmoduleMemInf
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HwConvex
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.MetricBall
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HmapsMapsTo

set_option autoImplicit false

namespace SubdomainZilberPink.BijectiveFderivCondition
open Matrix Complex Filter Topology SiegelModularVarieties

variable {g : ℕ} {Δ : Subgroup (submoduleAddSubmonoid g)}

private lemma aevalIdentityEqCard_2 {M : ℕ} {τ τ' : Pt g} {t : ℂ} (T : Finset (toLexInProof g M))
    (h : spanBound M τ' = t • spanBound M τ) : aevalIdentity_3 M T τ' = t ^ T.card * aevalIdentity_3 M T τ := by
  simp only [aevalIdentity_3, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma aevalIdentityLeSpanBound {M : ℕ} (T : Finset (toLexInProof g M)) (τ : Pt g) :
    ‖aevalIdentity_3 M T τ‖ ≤ ‖spanBound M τ‖ ^ T.card := by
  rw [aevalIdentity_3, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (spanBound M τ) i

private lemma aevalIdentity_105 {M : ℕ} (hθ : ∀ i, DifferentiableOnMatrixCondition fun τ : Pt g => spanBound M τ i)
    (T : Finset (toLexInProof g M)) : DifferentiableOnMatrixCondition (aevalIdentity_3 M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [DifferentiableOnMatrixCondition, aevalIdentity_3, differentiableOn_const]
  | insert i T hi ih =>
    simp only [DifferentiableOnMatrixCondition, aevalIdentity_3, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

theorem toPIdentity {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (hL : MatrixZModCondition g M 𝒯) {𝔩 : Lie g} {τ₀ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ₀)
    (hΔ : AtTopCondition_4 M (submoduleSubmodule 𝔩 τ₀) Δ) : ∃ C : ℕ, ∀ k : ℕ, ∃ E : Finset (Pt g), ↑E ⊆ submoduleSubmodule 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ minpolyIdentity 𝔩 τ₀ ∧
      ∀ u, SubgroupArithmeticActionSpanBound (submoduleSubmodule 𝔩 τ₀) Δ M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ submoduleSubmodule 𝔩 τ₀, u τ = 0 := by
  classical
  have h2 := submoduleMatrix_24
  have h3 := submoduleMemInf
  have h4 := hwHf
  have h6Impl := metricBall_2
  have h8Impl := hmapsMapsTo
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have isSymmInProof_32 : τ₀ ∈ pNeEval g := hN.1
  have hws : submoduleSubmodule 𝔩 τ₀ ⊆ pNeEval g := fun τ hτ => hτ.1
  obtain ⟨T, hT, hTne⟩ := hB.aevalIdentity_3 τ₀ isSymmInProof_32
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, hHstab_2, hKc, hK⟩ := differentiableOnIdentity_2 hL hN hΔ hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, hCardEqBy_22, hMvPowerSeries⟩ := hΦ.inv
  have mvPowerSeriesPderiv_3 : ∀ x ∈ D, Φ x ∈ submoduleSubmodule 𝔩 τ₀ := fun x hx => hΦ.evalDistinct ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have hSubmoduleSubmoduleIdentity_4 := (h8Impl g M 𝒯 hL (submoduleSubmodule 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, DifferentiableOnMatrixCondition fun τ : Pt g => spanBound M τ i := hB.differentiableAtGtTop
  have hwc : ContinuousOn (fun x => ‖spanBound M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (hSubmoduleSubmoduleIdentity_4 _ (hθ i)).continuousOn).norm
  have hPosIffNeZeroIdentity : ∀ x ∈ D, 0 < ‖spanBound M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (mvPowerSeriesPderiv_3 x hx)))
  have hByIdentity_274 : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.evalDistinct]; exact hHstab_2 hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [hMvPowerSeries x hx]
    exact hx
  have hIsCompactEqImageOfContinuousOn : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (hCardEqBy_22.mono (hHstab_2.trans hws))
  obtain ⟨C₆, hValueNonneg_59⟩ := h6Impl _ D (Ψ '' K) _ hΦ.op hIsCompactEqImageOfContinuousOn hByIdentity_274 hwc hPosIffNeZeroIdentity
  refine ⟨C₆ * (4 ^ g + 1) ^ minpolyIdentity 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, hHstab_3, hHstab, distInProof_12⟩ := hValueNonneg_59 (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact mvPowerSeriesPderiv_3 x (hHstab_3 hx)
  · refine Finset.card_image_le.trans (hHstab.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := hSubmoduleSubmoduleIdentity_4 _ ((aevalIdentity_105 hθ T).pow (k + 1))
  have hf2 := differentiableOnGt hΦ hu.differentiableAtGtTop
  have hzeroImpl : ∀ x ∈ E₀, aevalIdentity_3 M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have disjointEqPolynomialIff : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ submoduleSubmodule 𝔩 τ₀,
      ‖aevalIdentity_3 M T τ ^ (k + 1) * u τ‖ ≤ s * ‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ submoduleSubmodule 𝔩 τ₀, ‖aevalIdentity_3 M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have isSymmInProof_33 : τ' ∈ Φ '' D := by rw [hΦ.evalDistinct]; exact hHstab_2 hτ'
      obtain ⟨x, hx, rfl⟩ := isSymmInProof_33
      have hxs : Φ x ∈ pNeEval g := hws (mvPowerSeriesPderiv_3 x hx)
      have key : ‖aevalIdentity_3 M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖spanBound M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        distInProof_12 (fun y => aevalIdentity_3 M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) hzeroImpl
          (fun y hy => hPs (Φ y) (mvPowerSeriesPderiv_3 y hy)) x ⟨Φ x, hτ', hMvPowerSeries x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1  (hΔ.le hγ) (Φ x) hxs
      have e1 : aevalIdentity_3 M T (arithmeticActionImpl γ.1 (Φ x)) ^ (k + 1) * u (arithmeticActionImpl γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) *   (aevalIdentity_3 M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [aevalIdentityEqCard_2 T ht,               hu.inv _ (mvPowerSeriesPderiv_3 x hx) _ hτ t ⟨⟨γ, hγ, rfl⟩, ht⟩, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul,  norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k)  * ‖aevalIdentity_3 M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) +    k) * (s / 2 * ‖spanBound M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left   key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨LinearIndependentEvalCondition, hCuImpl⟩ := hu.bdd
  have hP0 : ∀ τ ∈ submoduleSubmodule 𝔩 τ₀,
      ‖aevalIdentity_3 M T τ ^ (k + 1) * u τ‖ ≤ max LinearIndependentEvalCondition 0 * ‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖aevalIdentity_3 M T τ‖ ≤ ‖spanBound M τ‖ ^ (4 ^ g) := hcard ▸ aevalIdentityLeSpanBound T τ
    rw [norm_mul, norm_pow]
    calc ‖aevalIdentity_3 M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖spanBound M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max LinearIndependentEvalCondition 0 * ‖spanBound M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((hCuImpl τ hτ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max LinearIndependentEvalCondition 0 * ‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have hPj : ∀ j : ℕ, ∀ τ ∈ submoduleSubmodule 𝔩 τ₀,
      ‖aevalIdentity_3 M T τ ^ (k + 1) * u τ‖ ≤ max LinearIndependentEvalCondition 0 / 2 ^ j * ‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := disjointEqPolynomialIff _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ submoduleSubmodule 𝔩 τ₀, aevalIdentity_3 M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max LinearIndependentEvalCondition 0 / 2 ^ j * ‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max LinearIndependentEvalCondition 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => hPj j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.evalDistinct]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (mvPowerSeriesPderiv_3 y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ hTne)
  · exact h x hx

end SubdomainZilberPink.BijectiveFderivCondition
