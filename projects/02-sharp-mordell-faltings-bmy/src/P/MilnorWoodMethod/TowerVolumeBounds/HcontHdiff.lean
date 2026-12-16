import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.Core.MemNhdsWithinContinuousWithinAtTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X]

private lemma normBoundInProof_15 {N : ℕ} (v : Space N) : detIdentity v ≤ N * ‖v‖ ^ 2 := by
  unfold detIdentity
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

theorem hcontHdiff (hS : FderivMvPolynomialCondition) {N : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X N} (hU : U.MvPolynomialEvalCondition) {D : Set X}
    (hD : U.Ω ⊆ closure D) (hDU : D ⊆ U.Ω) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) {g e : X → ℂ} (hg : U.OpensDifferentiableAtToMulData g)
    (he : U.OpensDifferentiableAtToMulData e) (he1 : e x₀ = 1) {Λ : X → ℝ} (hΛ : ContinuousOn Λ U.Ω) {C : ℝ} (μ : ℕ)
    (hb : ∀ w ∈ D, ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (detIdentity (U.p w - U.p x₀) + ‖1 - e w‖ ^ 2) ^ μ) :
    U.IsLocalRingMaximalIdealCondition g x₀ μ := by
  obtain ⟨hpc, -, -, hsigImpl, t2SpaceInProof_4, hcont, -, -⟩ := hS N X U hU
  obtain ⟨O, σ, hσ, hxO, hOneLeAlgebraMap, hdiff⟩ := (t2SpaceInProof_4 e).1 he x₀ hx₀
  set mvPolynomialInProof_1018 := U.p x₀
  have hdA : DifferentiableAt ℂ (e ∘ σ) mvPolynomialInProof_1018 := hdiff.differentiableAt (hσ.1.mem_nhds hxO)
  obtain ⟨K, hK⟩ := hdA.hasFDerivAt.isBigO_sub.bound
  have htend : Tendsto U.p (𝓝[U.Ω] x₀) (𝓝 mvPolynomialInProof_1018) := hpc x₀ hx₀
  have h1 : ∀ᶠ w in 𝓝[U.Ω] x₀, ‖e (σ (U.p w)) - e (σ mvPolynomialInProof_1018)‖ ≤ K * ‖U.p w - mvPolynomialInProof_1018‖ := htend.eventually hK
  have h2 : ∀ᶠ w in 𝓝[U.Ω] x₀, σ (U.p w) = w := by
    have := hsigImpl O σ hσ mvPolynomialInProof_1018 hxO
    rwa [hOneLeAlgebraMap] at this
  have h3 : ∀ᶠ w in 𝓝[U.Ω] x₀, Λ w < Λ x₀ + 1 :=
    (hΛ x₀ hx₀).eventually (gt_mem_nhds (lt_add_one (Λ x₀)))
  set A : ℝ := max C 0 * Real.exp (Λ x₀ + 1) * (N + K ^ 2) ^ μ with hA
  have hA0Impl : 0 ≤ A := by positivity
  have hloc : ∀ᶠ w in 𝓝[U.Ω] x₀, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - mvPolynomialInProof_1018‖ ^ μ := by
    filter_upwards [h1, h2, h3] with w hw1 hw2Impl hPowIdentity_11 hDerivativeEqPos
    rw [hw2Impl, hOneLeAlgebraMap, he1] at hw1
    have hKEqPeriodPair : ‖1 - e w‖ ^ 2 ≤ K ^ 2 * ‖U.p w - mvPolynomialInProof_1018‖ ^ 2 := by
      rw [norm_sub_rev, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw1 2
    have hsum : detIdentity (U.p w - mvPolynomialInProof_1018) + ‖1 - e w‖ ^ 2 ≤ (N + K ^ 2) * ‖U.p w - mvPolynomialInProof_1018‖ ^ 2 := by
      have := normBoundInProof_15 (U.p w - mvPolynomialInProof_1018)
      nlinarith
    have hnn : 0 ≤ detIdentity (U.p w - mvPolynomialInProof_1018) + ‖1 - e w‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    have hpowImpl : (detIdentity (U.p w - mvPolynomialInProof_1018) + ‖1 - e w‖ ^ 2) ^ μ ≤ (N + K ^ 2) ^ μ * (‖U.p w - mvPolynomialInProof_1018‖ ^ μ) ^ 2 := by
      calc _ ≤ ((N + K ^ 2) * ‖U.p w - mvPolynomialInProof_1018‖ ^ 2) ^ μ := pow_le_pow_left₀ hnn hsum μ
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 μ]
    have hexpImpl : Real.exp (Λ w) ≤ Real.exp (Λ x₀ + 1) := Real.exp_le_exp.2 hPowIdentity_11.le
    have hsq : ‖g w‖ ^ 2 ≤ A * (‖U.p w - mvPolynomialInProof_1018‖ ^ μ) ^ 2 := by
      calc ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (detIdentity (U.p w - mvPolynomialInProof_1018) + ‖1 - e w‖ ^ 2) ^ μ := hb w hDerivativeEqPos
        _ ≤ max C 0 * Real.exp (Λ w) * (detIdentity (U.p w - mvPolynomialInProof_1018) + ‖1 - e w‖ ^ 2) ^ μ := by
          gcongr
          · exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (Λ x₀ + 1) * ((N + K ^ 2) ^ μ * (‖U.p w - mvPolynomialInProof_1018‖ ^ μ) ^ 2) := by
          gcongr
        _ = A * (‖U.p w - mvPolynomialInProof_1018‖ ^ μ) ^ 2 := by rw [hA]; ring
    calc ‖g w‖ = Real.sqrt (‖g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A * (‖U.p w - mvPolynomialInProof_1018‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * ‖U.p w - mvPolynomialInProof_1018‖ ^ μ := by
        rw [Real.sqrt_mul hA0Impl, Real.sqrt_sq (by positivity)]
  obtain ⟨S, hS, hSsubImpl⟩ : ∃ S ∈ 𝓝[U.Ω] x₀, ∀ w ∈ S, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - mvPolynomialInProof_1018‖ ^ μ :=
    ⟨_, hloc, fun w hw => hw⟩
  obtain ⟨t, ht, hxt, htS⟩ := mem_nhdsWithin.1 hS
  refine ⟨Real.sqrt A, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)) self_mem_nhdsWithin] with z hz
  obtain ⟨hzt, hPullEqBy⟩ := hz
  have hClosureEqInterClosure : z ∈ closure (t ∩ D) := ht.inter_closure ⟨hzt, hD hPullEqBy⟩
  have hInterIdentity_3 : t ∩ D ⊆ U.Ω := fun w hw => hDU hw.2
  have hgcImpl : ContinuousWithinAt (fun w => ‖g w‖) (t ∩ D) z :=
    ((hcont g hg z hPullEqBy).norm).mono hInterIdentity_3
  have hContinuousWithinAtIdentity : ContinuousWithinAt (fun w => Real.sqrt A * ‖U.p w - mvPolynomialInProof_1018‖ ^ μ) (t ∩ D) z :=
    (((((hpc z hPullEqBy).sub continuousWithinAt_const).norm).pow μ).const_smul (Real.sqrt A)).mono hInterIdentity_3
  exact ContinuousWithinAt.closure_le hClosureEqInterClosure hgcImpl hContinuousWithinAtIdentity fun w hw => hSsubImpl w (htS ⟨hw.1, hInterIdentity_3 hw⟩) hw.2

end Arithmetic.MilnorWood.Core.MemNhdsWithinContinuousWithinAtTheory
