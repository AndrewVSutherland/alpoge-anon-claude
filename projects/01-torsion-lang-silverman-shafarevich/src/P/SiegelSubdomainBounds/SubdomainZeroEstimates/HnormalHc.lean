import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.FromBlocksHc
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubmoduleMatrix

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex

variable {g : ℕ}

private theorem arithmeticActionIdentity (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  have hmul : derivationInProof (γ * δ).1 = derivationInProof γ.1 * derivationInProof δ.1 := by
    exact Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, hmul, ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1]

private theorem arithmeticActionEqEval (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := zmultiplesInProof g
  have honeImpl : derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 := by simp [derivationInProof]
  rw [h1, honeImpl, (h3 τ).1]

private theorem arithmeticActionMembership (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem continuousOnArithmeticAction_2 (γ : submoduleAddSubmonoid g) : ContinuousOn (arithmeticActionImpl γ.1) (pNeEval g) := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  have : arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) := funext fun τ => h1 γ.1 τ
  rw [this]
  exact (h4 _ (h2 γ).1).1

private theorem spanBoundEqCard {M : ℕ} {σ τ : Pt g} (π : toLexInProof g M ≃ toLexInProof g M) (ζ : toLexInProof g M → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (s : ℂ) (h : ∀ i, spanBound M σ (π i) = s * ζ i * spanBound M τ i)
    (T : Finset (toLexInProof g M)) :
    ‖spanBound M σ‖ ≤ ‖s‖ * ‖spanBound M τ‖ ∧
      ‖aevalIdentity_3 M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ T.card * ‖aevalIdentity_3 M T τ‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [← π.apply_symm_apply j, h, norm_mul, norm_mul, hζ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  · simp only [aevalIdentity_3, Finset.prod_map, Equiv.coe_toEmbedding, h, norm_prod, norm_mul, hζ,
      Finset.prod_mul_distrib, Finset.prod_const, norm_pow, one_pow, mul_one]

theorem hnormalHc : IsCompactSpanBoundCondition := by
  intro g M 𝒯 hL ε hε
  obtain ⟨-, hnormal, hfin, -⟩ := submoduleMatrix_24 g M 𝒯 hL
  obtain ⟨hM, -, c, c', -, hc', hcc, -, hred, -, hB⟩ := hL
  obtain ⟨-, hdownImpl, hcpt, -, -⟩ := fromBlocksHc g
  obtain ⟨C, δ, hδ, hdec⟩ := hB.decay
  set R : ℝ := -Real.log (ε * δ ^ 4 ^ g / C) / δ with hR
  set K₀ : Set (Pt g) := {σ | MatrixIsSymmHermiteHermiteData c' σ ∧ relBoundArithmeticAction σ ≤ R}
  have hReps : K₀ ⊆ pNeEval g := fun σ hσ => hσ.1.1
  set reps : Set (submoduleAddSubmonoid g) := Set.range fun q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M => q.out
  have hRepsEqFiniteRange : reps.Finite := Set.finite_range _
  refine ⟨⋃ r ∈ reps, arithmeticActionImpl r.1 '' K₀, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun r _ => Set.image_subset_iff.2 fun σ hσ => arithmeticActionMembership r (hReps hσ)
  · exact hRepsEqFiniteRange.isCompact_biUnion fun r _ =>
      (hcpt c' R hc').image_of_continuousOn ((continuousOnArithmeticAction_2 r).mono hReps)
  intro T hT τ hτ hineq
  obtain ⟨γ, hγ⟩ := hred τ hτ
  have hσ : MatrixIsSymmHermiteHermiteData c' (arithmeticActionImpl γ.1 τ) := hdownImpl c c' _ hc' hcc hγ
  obtain ⟨π, ζ, hζ, numberFieldHouse_2, hs⟩ := hB.mono γ
  obtain ⟨s, -, hsi⟩ := hs τ hτ
  have hIsPrimitiveRootEqPowOfCoprime : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))
  obtain ⟨hnorm, hCLeHi⟩ := spanBoundEqCard π ζ hIsPrimitiveRootEqPowOfCoprime s hsi T
  rw [hB.card T hT] at hCLeHi
  have infinitePlaceInProof_41 : ε * ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ ^ 4 ^ g ≤ ‖aevalIdentity_3 M (T.map π.toEmbedding) (arithmeticActionImpl γ.1 τ)‖ := by
    rw [hCLeHi]
    calc ε * ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ ^ 4 ^ g ≤ ε * (‖s‖ * ‖spanBound M τ‖) ^ 4 ^ g := by gcongr
      _ = ‖s‖ ^ 4 ^ g * (ε * ‖spanBound M τ‖ ^ 4 ^ g) := by ring
      _ ≤ ‖s‖ ^ 4 ^ g * ‖aevalIdentity_3 M T τ‖ := by gcongr
  obtain ⟨⟨i, hi⟩, -, hReps_2⟩ := hdec _ hσ
  have hlowImpl : ε * δ ^ 4 ^ g ≤ C * Real.exp (-(δ * relBoundArithmeticAction (arithmeticActionImpl γ.1 τ))) := by
    calc ε * δ ^ 4 ^ g ≤ ε * ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ ^ 4 ^ g := by
          gcongr
          exact hi.trans (norm_le_pi_norm _ i)
      _ ≤ _ := infinitePlaceInProof_41
      _ ≤ _ := hReps_2 _ (numberFieldHouse_2 T hT)
  have hpos : 0 < ε * δ ^ 4 ^ g := by positivity
  have hC : 0 < C := by
    by_contra hC
    have : C * Real.exp (-(δ * relBoundArithmeticAction (arithmeticActionImpl γ.1 τ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos _).le
    linarith
  have htrImpl : relBoundArithmeticAction (arithmeticActionImpl γ.1 τ) ≤ R := by
    have h1 : ε * δ ^ 4 ^ g / C ≤ Real.exp (-(δ * relBoundArithmeticAction (arithmeticActionImpl γ.1 τ))) := by
      rw [div_le_iff₀ hC]; linarith
    have h2 := Real.log_le_log (div_pos hpos hC) h1
    rw [Real.log_exp] at h2
    rw [hR, le_div_iff₀ hδ]
    linarith
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (adjoinLeSubmodule g M) γ⁻¹
  set r : submoduleAddSubmonoid g := (QuotientGroup.mk γ⁻¹ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out
  refine ⟨r * h⁻¹ * r⁻¹, hnormal.conj_mem _ (inv_mem h.2) r, arithmeticActionImpl r.1 (arithmeticActionImpl γ.1 τ),
    Set.mem_biUnion ⟨_, rfl⟩ ⟨_, ⟨hσ, htrImpl⟩, rfl⟩, ?_⟩
  have sizedInProof_31 : arithmeticActionImpl γ.1 τ ∈ pNeEval g := hσ.1
  rw [← arithmeticActionIdentity _ _ sizedInProof_31, ← arithmeticActionIdentity _ _ hτ]
  have : r * h⁻¹ * r⁻¹ * r * γ = 1 := by rw [hh, Subgroup.coe_inv]; group
  rw [this, arithmeticActionEqEval]

end SiegelModularVarieties
