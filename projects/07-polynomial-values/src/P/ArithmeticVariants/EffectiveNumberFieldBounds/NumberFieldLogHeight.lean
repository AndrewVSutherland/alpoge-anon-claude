module
public import P.DiophantineApplications.BoundedHeightCurvePoints.UniformCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField Real Module

private theorem oneBound_13 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (n : ℕ) : w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := fun x : F => w x) (by simp) (by simp)
    (fun x y => w.add_le x y)

private theorem finitePlaceEqZero_2 {F : Type} [Field F] [NumberField F] (n : ℕ) :
    ∑ᶠ w : FinitePlace F, log⁺ (w (n : F)) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun w => (posLog_eq_zero_iff _).mpr ?_
  rw [abs_of_nonneg (apply_nonneg w _)]
  exact oneBound_13 w n

private theorem infinitePlaceEqFinrank_14 {F : Type} [Field F] [NumberField F] {n : ℕ}
    (hn : 0 < n) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w (n : F)) = finrank ℚ F * log n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast hn
  simp_rw [InfinitePlace.map_natCast, posLog_eq_log h1, ← Finset.sum_mul]
  rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum]

theorem numberFieldLogHeight : NumberFieldLogHeightCondition_13 := by
  intro F _ _ n hn
  rw [NumberField.logHeight₁_eq, infinitePlaceEqFinrank_14 hn,
    finitePlaceEqZero_2, add_zero]

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
