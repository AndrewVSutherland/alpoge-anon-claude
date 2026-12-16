import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma valueEqZero_850 {W : SpaceMvPolynomialIsCoveringMapOnData X n} {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.OpensDifferentiableAtToMulData f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.OpensDifferentiableAtToMulData f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

private lemma powMembership_55 {W : SpaceMvPolynomialIsCoveringMapOnData X n} {φ β ψ : X → ℝ} {h f : X → ℂ} (k : ℕ)
    (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.isBoundedAtImInftyGtModularForm β) (hf : f ∈ W.countableLeIntermediateField φ) :
    (fun x => h x ^ k) * f ∈ W.countableLeIntermediateField ψ := by
  obtain ⟨t2SpaceInProof_4, hzeroImpl, C, hC⟩ := hh
  obtain ⟨hCover_7, hFrameIdentity_14, hOfMap⟩ := hf
  refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hFrameIdentity_14 x hx], ?_⟩
  · exact ((t2SpaceInProof_4 O σ hσ).pow k).mul (hCover_7 O σ hσ)
  set C₀ := max C 0
  have key : ∀ x ∈ W.Ω, ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ≤
      ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
    intro x hx
    have hb : ‖h x‖ ^ 2 ≤ C₀ * Real.exp (β x) :=
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    simp only [Pi.mul_apply, hψ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hC₀ _)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have hpowImpl : (‖h x‖ ^ 2) ^ k ≤ (C₀ * Real.exp (β x)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hb k
    calc ‖h x ^ k * f x‖ ^ 2 * Real.exp (-(φ x + k * β x))
        = (‖h x‖ ^ 2) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) := by
          rw [norm_mul, norm_pow]; ring
      _ ≤ (C₀ * Real.exp (β x)) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) :=
          mul_le_mul_of_nonneg_right hpowImpl (by positivity)
      _ = C₀ ^ k * (‖f x‖ ^ 2 * (Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k)) := by ring
      _ = C₀ ^ k * (‖f x‖ ^ 2 * Real.exp (-φ x)) := by rw [e1]
  calc W.eNNRealLeMetric (fun x => ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)))
      ≤ W.eNNRealLeMetric (fun x => ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))) := by
        refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
    _ = ENNReal.ofReal (C₀ ^ k) * W.eNNRealLeMetric (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
        simp only [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hOfMap

private lemma dimBound_52 (fderivIdentity_2 : FderivMvPolynomialCondition) {W : SpaceMvPolynomialIsCoveringMapOnData X n} (hW : W.MvPolynomialEvalCondition) {φ β ψ : X → ℝ}
    {h : X → ℂ} (k : ℕ) (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.isBoundedAtImInftyGtModularForm β)
    (hdenseImpl : W.Ω ⊆ closure {x ∈ W.Ω | h x ≠ 0}) (hfin : Module.Finite ℂ (Submodule.span ℂ (W.countableLeIntermediateField ψ))) :
    dim (W.countableLeIntermediateField φ) ≤ dim (W.countableLeIntermediateField ψ) := by
  have bGt := fderivIdentity_2 n X W hW
  set M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ (fun x => h x ^ k)
  have hmapImpl : (Submodule.span ℂ (W.countableLeIntermediateField φ)).map M ≤ Submodule.span ℂ (W.countableLeIntermediateField ψ) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact powMembership_55 k hψ hh hf
  let L : Submodule.span ℂ (W.countableLeIntermediateField φ) →ₗ[ℂ] Submodule.span ℂ (W.countableLeIntermediateField ψ) :=
    (M.comp (Submodule.span ℂ (W.countableLeIntermediateField φ)).subtype).codRestrict _ fun f => hmapImpl (Submodule.mem_map_of_mem f.2)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ frInProof_2
    have hMf : ∀ x, h x ^ k * f x = 0 := fun x => congrFun (congrArg Subtype.val frInProof_2) x
    obtain ⟨hCover_7, hFrameIdentity_14⟩ := valueEqZero_850 (fun g hg => ⟨hg.1, hg.2.1⟩) hf
    have hcont := bGt.2.2.2.2.2.1 f hCover_7
    have heq : EqOn f 0 W.Ω := by
      refine EqOn.of_subset_closure (s := {x ∈ W.Ω | h x ≠ 0}) ?_ hcont continuousOn_const
        (fun x hx => hx.1) hdenseImpl
      intro x hx
      simpa [hx.2] using hMf x
    ext x
    by_cases hx : x ∈ W.Ω
    · exact heq hx
    · exact hFrameIdentity_14 x hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma closureInclusion_5 {X' : Type} [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, hSubringMemDep, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', hMemClosureIffNhdsImageMemNhds_2, rfl⟩, hMemClosureIffNhdsImageMemNhds⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds hSubringMemDep ht)
  exact ⟨z', hMemClosureIffNhdsImageMemNhds_2, hMemClosureIffNhdsImageMemNhds⟩

theorem coverSubmodule : ModelConditionCondition_94 := by
  intro l n X X' _ _ U π d φ β h k hU hcov hφ hβ hh h0
  have hspImpl : U.MvPolynomialEvalCondition := hU.1
  have cover := l.cover n X X' U π d hspImpl hcov
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition (φ + (k : ℝ) • β) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)
  obtain ⟨x₀, hx₀⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.mp h0
  have hByIdentity_22 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ (hh.2.1 x₀ hx)
  have hdenseImpl : U.Ω ⊆ closure {x ∈ U.Ω | h x ≠ 0} :=
    ((l.fderivIdentity_2 n X U hspImpl).2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hByIdentity_22, hx₀⟩).1
  refine ⟨dimBound_52 l.fderivIdentity_2 hspImpl k (fun _ => rfl) hh hdenseImpl
    (l.sliceInProof n X U hspImpl |>.2 _ primeFactorsInProof_6).1, ?_⟩
  have hPullEqBy_8 : h ∘ π ∈ (U.pull π).isBoundedAtImInftyGtModularForm (β ∘ π) := by
    obtain ⟨t2SpaceInProof_4, hzeroImpl, C, hC⟩ := hh
    exact ⟨cover.2.2.1 h t2SpaceInProof_4, fun z hz => hzeroImpl (π z) hz, C, fun z hz => hC (π z) hz⟩
  have hPullEqBy_7 : (U.pull π).Ω ⊆ closure {z ∈ (U.pull π).Ω | (h ∘ π) z ≠ 0} := by
    exact closureInclusion_5 hcov.1 hdenseImpl
  exact dimBound_52 l.fderivIdentity_2 cover.1 k (fun _ => rfl) hPullEqBy_8 hPullEqBy_7
    (l.sliceInProof n X' (U.pull π) cover.1 |>.2 _ (cover.2.2.2.2.2.1 _ primeFactorsInProof_6)).1

end Arithmetic.MilnorWood.VolumePositivity
