module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field
open scoped NNReal NumberField

theorem stepCondition_2 {𝔏 : Type*} [CompleteRankLattice 𝔏] (A : ℝ≥0) (x : L2Filtration 𝔏) : StepCondition (x.truncate A) A := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [L2Filtration.stepIdentity, if_pos le_rfl]
  · have hA : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
    have h1 : ¬ a ≤ -(A : ℝ) := fun h => by linarith
    rw [L2Filtration.stepIdentity, if_neg h1, if_neg (not_le.2 ha)]

namespace AeOfAeMapMeasureUnionNullTheory

open MeasureTheory

theorem maxLePow_16 {A s t : ℝ} (ht : |t| ≤ A) : (max (|s| - A) 0) ^ 2 ≤ (s - t) ^ 2 := by
  have h1 : max (|s| - A) 0 ≤ |s - t| :=
    max_le (by have := abs_sub_abs_le_abs_sub s t; linarith) (abs_nonneg _)
  have h2 : 0 ≤ max (|s| - A) 0 := le_max_right _ _
  calc (max (|s| - A) 0) ^ 2 ≤ |s - t| ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (s - t) ^ 2 := sq_abs _

theorem mBound_13 {𝔏 : Type*} [CompleteRankLattice 𝔏] {A : ℝ≥0} {z : L2Filtration 𝔏} (hz : StepCondition z A) :
    ∀ᵐ t ∂z.rankMeasure, |t| ≤ (A : ℝ) := by
  have hlowImpl : z.rankMeasure (Set.Iio (-(A : ℝ))) = 0 := by
    have h := L2Filtration.realEqStep_2 z (-(A : ℝ))
    rw [hz.1] at h
    have h0 : z.rankMeasure.real (Set.Iio (-(A : ℝ))) = 0 := by rw [h]; simp [totalRank]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have hAddBound_17 : z.rankMeasure (Set.Ioi (A : ℝ)) = 0 := by
    have hU : Set.Ioi (A : ℝ) = ⋃ n : ℕ, Set.Ici ((A : ℝ) + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    refine measure_iUnion_null fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := L2Filtration.rankMeasure_Ici_eq_val_step z ((A : ℝ) + 1 / ((n : ℝ) + 1))
    rw [hz.2 _ (by linarith), CompleteRankLattice.val_bot] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have mvPolynomialInProof_1019 : z.rankMeasure (Set.Iio (-(A : ℝ)) ∪ Set.Ioi (A : ℝ)) = 0 := measure_union_null hlowImpl hAddBound_17
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht => ?_) mvPolynomialInProof_1019
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h | h
  · exact Or.inr h
  · exact Or.inl (by simp only [Set.mem_Iio]; linarith)

end AeOfAeMapMeasureUnionNullTheory

open AeOfAeMapMeasureUnionNullTheory MeasureTheory in
theorem distBound_41 {𝔏 : Type*} [CompleteRankLattice 𝔏] (A : ℝ≥0) (x z : L2Filtration 𝔏) (hz : StepCondition z A) :
    dist x (x.truncate A) ≤ dist x z := by
  have hae : ∀ᵐ p ∂ L2Filtration.jointRankMeasure x z, |p.2| ≤ (A : ℝ) := by
    have h := mBound_13 hz
    rw [← L2Filtration.map_snd_jointRankMeasure x z] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (L2Filtration.jointRankMeasure x z) :=
    ((L2Filtration.memLpGtMeasure x z).sub (L2Filtration.memLpGtMeasure_2 x z)).integrable_sq
  have hc : Continuous fun a : ℝ => (max (|a| - (A : ℝ)) 0) ^ 2 := by fun_prop
  have key : dist x (x.truncate A) ^ 2 ≤ dist x z ^ 2 := by
    rw [L2Filtration.distEqMax A x, L2Filtration.dist_sq_eq_integral_sq_sub x z, ← L2Filtration.map_fst_jointRankMeasure x z,
      integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    refine integral_mono_ae ?_ hint (hae.mono fun p hp => maxLePow_16 hp)
    refine hint.mono' (hc.comp continuous_fst).aestronglyMeasurable (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact maxLePow_16 hp
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 key

theorem disjointUnionRight {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {I : Finset MixedAlphabetIndex}
    {x : h.W.M.F} (hx : RenamingDisjointCondition I x) (A : ℝ≥0) : RenamingDisjointCondition I (x.truncate A) := by
  intro g I' hg hd
  have h1 := hx g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at h1 ⊢
  unfold GaussianGeometry.actFiltration at h1 ⊢
  rw [FiniteMassSubmoduleSystem.coneIdentity_6, h1]

end ArtinLSeries.PlaceApproximation
