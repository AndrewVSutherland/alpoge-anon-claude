import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound
import P.MilnorWoodMethod.VolumePositivity.DimBound
import P.MilnorWoodMethod.VolumePositivity.IoiBound

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

variable {X : Type} {n : ℕ}

private lemma valueNonneg_56 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) : 0 ≤ U.α x := by
  apply Real.log_nonneg
  have : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma addInclusion_2 [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ψ : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    U.countableLeIntermediateField ψ ⊆ U.countableLeIntermediateField (ψ + t • U.α) := by
  rintro f ⟨differentiableAtGtTop, zero, hENNRealGt⟩
  refine ⟨differentiableAtGtTop, zero, lt_of_le_of_lt ?_ hENNRealGt⟩
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg ht (valueNonneg_56 U x)]

theorem submoduleSmulMem : GeneratorsConditionCondition_7 := by
  intro l cs _ _ n X X' _ _ U π e φ hU hπ hφ
  have hspImpl : U.MvPolynomialEvalCondition := hU.1
  have transcendentalAlgebraMap_9 : U.LinearIndependentCondition U.α := (l.detIdentityZeroLeOne (n + 1) X U hspImpl).2.2.2.2.2.2.1
  have primeFactorsInProof_6 : ∀ a b : ℝ, U.ContinuousOnClosedBallCondition (a • (φ + b • U.α)) := fun a b =>
    Submodule.smul_mem _ a (Submodule.add_mem _ hφ (Submodule.smul_mem _ b (Submodule.subset_span transcendentalAlgebraMap_9)))
  have hfin := (l.sliceInProof (n + 1) X U hspImpl).2
  obtain ⟨c, hc⟩ := FinsumMemEqZeroOfForallEqZeroImageTheory.dimBound_16 l cs.separation U π e hU hπ
  have key := IsCoboundedUnderLimsupLeOfLeTheory.ioiBound_7 (n + 1) e
    (fun ε s => (((n + 1).factorial * dim ((U.pull π).countableLeIntermediateField (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ))
    (fun ε s => (((n + 1).factorial * dim (U.countableLeIntermediateField (s • (φ + ε • U.α)))) : ℝ)) (fun _ _ => by positivity)
    ?_ ?_
  · exact key
  · intro ε _
    have hε : U.ContinuousOnClosedBallCondition (φ + ε • U.α) := by simpa using primeFactorsInProof_6 1 ε
    obtain ⟨C, hC⟩ := (hfin _ hε).2.2.2.2
    refine ⟨(n + 1).factorial * C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    have := hC s hs
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim (U.countableLeIntermediateField (s • (φ + ε • U.α)))) : ℝ)
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hfac
      _ = (n + 1).factorial * C * s ^ (n + 1) := by ring
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 ((c : ℝ) / ε))] with s hs
    have hPolynomialIdentity_3 : (c : ℝ) ≤ s * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hs)
    set ψ := s • (φ + ε • U.α) with hψ
    have h1 : dim ((U.pull π).countableLeIntermediateField (s • (φ ∘ π + ε • (U.pull π).α))) ≤ e * dim (U.countableLeIntermediateField (ψ + (c : ℝ) • U.α)) :=
      hc ψ (primeFactorsInProof_6 s ε)
    have hfunImpl : ψ + (c : ℝ) • U.α + (s * ε - c) • U.α = s • (φ + (2 * ε) • U.α) := by
      funext x
      simp only [hψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : U.countableLeIntermediateField (ψ + (c : ℝ) • U.α) ⊆ U.countableLeIntermediateField (s • (φ + (2 * ε) • U.α)) := by
      rw [← hfunImpl]
      exact addInclusion_2 U _ (by linarith)
    have := (hfin _ (primeFactorsInProof_6 s (2 * ε))).1
    have h3 : dim (U.countableLeIntermediateField (ψ + (c : ℝ) • U.α)) ≤ dim (U.countableLeIntermediateField (s • (φ + (2 * ε) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono h2)
    have h4 : dim ((U.pull π).countableLeIntermediateField (s • (φ ∘ π + ε • (U.pull π).α))) ≤
        e * dim (U.countableLeIntermediateField (s • (φ + (2 * ε) • U.α))) := h1.trans (Nat.mul_le_mul_left e h3)
    have h5 : (dim ((U.pull π).countableLeIntermediateField (s • (φ ∘ π + ε • (U.pull π).α))) : ℝ) ≤
        e * dim (U.countableLeIntermediateField (s • (φ + (2 * ε) • U.α))) := by exact_mod_cast h4
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim ((U.pull π).countableLeIntermediateField (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ)
        ≤ (n + 1).factorial * (e * dim (U.countableLeIntermediateField (s • (φ + (2 * ε) • U.α)))) :=
          mul_le_mul_of_nonneg_left h5 hfac
      _ = e * (((n + 1).factorial * dim (U.countableLeIntermediateField (s • (φ + (2 * ε) • U.α)))) : ℝ) := by ring

end Arithmetic.MilnorWood.VolumePositivity
