module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.LoBlock

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinLSeries.IntervalIntegralFloorMonoTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]


private theorem measurableInProof_17 {η' : ℝ} {f : ℝ → ℝ} (hf : LiftIndicatorBaseCondition η' f) : Measurable f := by
  have e : f = (fun k : ℤ => f (η' * k)) ∘ (fun u : ℝ => ⌊u / η'⌋) := funext hf
  rw [e]
  exact (measurable_of_countable _).comp ((Int.floor_mono.measurable).comp (measurable_id.div_const η'))

private theorem intervalIntegrableGtExp_6 {a b : ℝ → ℝ} {B : ℝ} (U : ℝ) (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, |a u| ≤ B) (hbbImpl : ∀ u, |b u| ≤ B) :
    IntervalIntegrable (fun u => a u * b u * Real.exp (-u)) MeasureTheory.volume 0 U := by
  have he : IntervalIntegrable (fun u => Real.exp (-u)) MeasureTheory.volume 0 U :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegrable_iff] at he ⊢
  refine MeasureTheory.Integrable.bdd_mul (c := B * B) he (ha.mul hb).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hab 0)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hab u) (hbbImpl u) (abs_nonneg _) hB

theorem addIdentity_497 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) {η' B : ℝ} (hη : 0 < η') (f f' g g' : G → ℝ → ℝ)
    (hf : ∀ τ, LiftIndicatorBaseCondition η' (f τ)) (hf' : ∀ τ, LiftIndicatorBaseCondition η' (f' τ)) (hg : ∀ τ, LiftIndicatorBaseCondition η' (g τ))
    (hg' : ∀ τ, LiftIndicatorBaseCondition η' (g' τ)) (hfb : ∀ τ u, |f τ u| ≤ B) (hBBound_15 : ∀ τ u, |f' τ u| ≤ B)
    (hgb : ∀ τ u, |g τ u| ≤ B) (hBBound_16 : ∀ τ u, |g' τ u| ≤ B) :
    iicPrime_2 sh K₀ Z U (f + f') (g + g') =
      iicPrime_2 sh K₀ Z U f g + iicPrime_2 sh K₀ Z U f g' + iicPrime_2 sh K₀ Z U f' g +
        iicPrime_2 sh K₀ Z U f' g' := by
  have key : ∀ (p j : ℕ) (c τ : G),
      ∫ u in (0 : ℝ)..U, (f + f') τ (u - j * Real.log p) * (g + g') (c ^ j * τ) u * Real.exp (-u) =
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) := by
    intro p j c τ
    have memSupportIffCoeffSum : Measurable (fun u => f τ (u - (j : ℝ) * Real.log p)) := (measurableInProof_17 (hf τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have mf' : Measurable (fun u => f' τ (u - (j : ℝ) * Real.log p)) := (measurableInProof_17 (hf' τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have lamBinEntropy := measurableInProof_17 (hg (c ^ j * τ))
    have submatrixIdentity_16 := measurableInProof_17 (hg' (c ^ j * τ))
    have i1Impl := intervalIntegrableGtExp_6 U memSupportIffCoeffSum lamBinEntropy (fun u => hfb τ _) (hgb _)
    have i2Impl := intervalIntegrableGtExp_6 U memSupportIffCoeffSum submatrixIdentity_16 (fun u => hfb τ _) (hBBound_16 _)
    have i3Impl := intervalIntegrableGtExp_6 U mf' lamBinEntropy (fun u => hBBound_15 τ _) (hgb _)
    have i4Impl := intervalIntegrableGtExp_6 U mf' submatrixIdentity_16 (fun u => hBBound_15 τ _) (hBBound_16 _)
    rw [← intervalIntegral.integral_add i1Impl i2Impl, ← intervalIntegral.integral_add (i1Impl.add i2Impl) i3Impl,
      ← intervalIntegral.integral_add ((i1Impl.add i2Impl).add i3Impl) i4Impl]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  unfold iicPrime_2
  simp_rw [key]
  simp only [mul_add, Finset.sum_add_distrib]

end ArtinLSeries.IntervalIntegralFloorMonoTheory
