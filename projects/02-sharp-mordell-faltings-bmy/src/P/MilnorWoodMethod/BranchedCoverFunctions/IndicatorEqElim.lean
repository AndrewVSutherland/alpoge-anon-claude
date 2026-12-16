import P.MilnorWoodMethod.BranchedCoverFunctions.CBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MeasurableSetTsumEqZeroTheory
open Hyperbolic (Space detIdentity)

open AddSubgroupRealCondition

variable {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r ρ : ℝ}

omit [TopologicalSpace X] in
theorem sumIdentity_196 (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (g : X → ℝ≥0∞) :
    C.eNNRealLeMetric g = ∫⁻ z : ℂ, ∑' x : C.detLogIff (fun _ => z), g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℂ).symm _
  exact (h.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding _).symm

theorem sumLtTop (sh : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) (hρ : 0 < ρ) {g : X → ℝ≥0}
    (hg : ContinuousOn g C.Ω) : ∫⁻ z in (mvPolynomialEval_14 C.Δ ρ)ᶜ, ∑' x : C.detLogIff (fun _ => z), (g x : ℝ≥0∞) < ⊤ := by
  obtain ⟨c, hc⟩ := cBound_17 sh hC (isCompactInProof C.Δ ρ)
    (fun z hz => mvPolynomialNeZero_21 hρ hz) (NNReal.continuous_coe.comp_continuousOn hg)
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (C.asIdealEqP : ℝ≥0∞) * ENNReal.ofReal c)
    (isOpenInProof_6 C.Δ ρ).measurableSet.compl fun z hz => ?_) ?_
  · obtain ⟨t, ht, τ, -, -, hτ⟩ := ballMembership sh hC (mvPolynomialNeZero_21 hρ hz)
    have hb := hτ _ (mem_ball_self ht)
    rw [sumIdentity_124 hb fun x => (g x : ℝ≥0∞)]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal c) fun i _ => ?_).trans (by simp)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc z hz _ (hb.mapsTo (mem_univ i))))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
      (isCompactInProof C.Δ ρ).measure_lt_top

theorem indicatorEqElim (h : C.MvPolynomialEvalCondition_7 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (g : X → ℝ≥0∞) (z : ℂ) :
    (mvPolynomialEval_14 C.Δ ρ).indicator (fun z => ∑' x : C.detLogIff (fun _ => z), g x) z =
      ∑ i, ∑' s : ↥(arithmeticInProof_5 (e i) ρ ∩ elimInProof_11 (β i) (e i) ⁻¹' {z}), g (σ i s) := by
  by_cases hz : z ∈ mvPolynomialEval_14 C.Δ ρ
  · have hb := bijOnIdentity h hρ hρr hz
    rw [indicator_of_mem hz, ← (hb.equiv _).tsum_eq fun x => g x,
      ← tsum_fintype (L := SummationFilter.unconditional _), ← ENNReal.tsum_sigma]
    exact (Equiv.subtypeProdEquivSigmaSubtype fun i s => s ∈ arithmeticInProof_5 (e i) ρ ∩ elimInProof_11 (β i) (e i) ⁻¹' {z}).tsum_eq
      fun w => g (σ w.1 w.2)
  · rw [indicator_of_notMem hz]
    refine (Finset.sum_eq_zero fun i _ => ENNReal.tsum_eq_zero.2 fun s => absurd ?_ hz).symm
    rw [← mem_singleton_iff.1 (mem_preimage.1 s.2.2)]
    exact (iffPowPosNormPosIff h hρ hρr i (transLeSubset _ hρr s.2.1)).2 s.2.1

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MeasurableSetTsumEqZeroTheory
