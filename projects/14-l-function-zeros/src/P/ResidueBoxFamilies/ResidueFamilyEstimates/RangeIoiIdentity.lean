module
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.AddIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TsubEqZeroOfLeLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem rangeIoiIdentity_8 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) (θ : ℝ≥0) :
    rangeIoi_14 sc.n a (fun m μ => min (a m μ) θ) =
      rangeIoi sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) := by
  have hm : ∀ m, Measurable (a m) := J.of_applyInProof.1
  have h1 := J.le_one
  have hs := J.supp
  have hmb : ∀ m, Measurable fun μ => min (a m μ) θ := fun m => (hm m).min measurable_const
  have hb1 : ∀ m μ, min (a m μ) θ ≤ 1 := fun m μ => (min_le_left _ _).trans (h1 m μ)
  have hbs : ∀ m μ, min (a m μ) θ ≠ 0 → 1 < μ ∧ μ < sc.lo := fun m μ h =>
    hs m μ fun h0 => h (by simp [h0])
  unfold rangeIoi_14 rangeIoi
  beta_reduce
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hBaseIdentity_8 := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 hm hm h1 h1 hs m
  have hOfApplyIdentity := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 hmb hmb hb1 hb1 hbs m
  have hOfApplyIdentity_9 := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 hm hmb h1 hb1 hs m
  have i2Impl : Integrable (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + ((min (a m μ) θ : ℝ≥0) : ℝ) * (min (a m μ) θ : ℝ≥0) / μ)
      (volume.restrict (Set.Ioi 0)) := hBaseIdentity_8.add hOfApplyIdentity
  have i3Impl : Integrable (fun μ : ℝ => 2 * ((a m μ : ℝ) * (min (a m μ) θ : ℝ≥0) / μ))
      (volume.restrict (Set.Ioi 0)) := hOfApplyIdentity_9.const_mul 2
  rw [← integral_add hBaseIdentity_8 hOfApplyIdentity, ← integral_const_mul, ← integral_sub i2Impl i3Impl]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases le_total (a m μ) θ with h | h
  · simp only [min_eq_left h, tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring
  · simp only [min_eq_right h, NNReal.coe_sub h]
    ring

end ArtinLSeries.ResidueFamilyEstimates.TsubEqZeroOfLeLeOneTheory
