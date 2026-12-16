module
public import P.EffectiveHeightBounds.FormHeights.NumberFieldLinearIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem relativeLogHeightCons_2 {n : ℕ} (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ relativeLogHeight x := by
  unfold relativeLogHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm w x := fun w => by
    unfold infiniteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) i₀ (by rw [h1, map_one])
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm v x := fun v => by
    unfold finiteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) i₀ (by rw [h1, map_one])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

theorem formHeightNonneg {n : ℕ} (α : Fin n → K) : 0 ≤ formHeight α := by
  unfold formHeight affineHeight
  exact div_nonneg (Real.log_nonneg (relativeLogHeightCons_2 _ 0 (by simp))) (Nat.cast_nonneg _)

theorem logNonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem oneBound_181 {n : ℕ} (x : Fin n → ℤ) (hx : x ≠ 0) : 1 ≤ arithmeticRoth_4 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have h : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    rw [← Int.cast_abs]
    exact_mod_cast h
  unfold arithmeticRoth_4
  exact le_ciSup_of_le (Finite.bddAbove_range fun i => |(x i : ℝ)|) i h1

theorem unfoldLogNonneg : NumberFieldFormHeightCondition :=
  ⟨fun F _ _ _ α => ⟨formHeightNonneg α, by
      unfold formHeightLog
      linarith [logNonneg (K := F)]⟩,
    fun _ x hx => oneBound_181 x hx⟩

end Arithmetic.Roth.Subspace
