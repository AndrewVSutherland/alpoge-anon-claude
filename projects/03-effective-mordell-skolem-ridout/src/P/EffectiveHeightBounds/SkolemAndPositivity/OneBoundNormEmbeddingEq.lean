module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

private theorem oneBound_25 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K _ y

private theorem formHeightLeLog {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hfin : ∀ (v : FinitePlace K) i, v (x i) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hinf : ∀ (w : InfinitePlace K) i, w (x i) ≤ B) : formHeight x ≤ Real.log B := by
  classical
  unfold formHeight affineHeight
  set y : Fin (n + 1) → K := Fin.cons 1 x with hy
  have hFinrankEqSubmodule : ∀ v : FinitePlace K, finiteNorm v y = 1 := by
    intro v
    unfold finiteNorm
    apply le_antisymm
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [y]
      · simpa [y] using hfin v i
    · have hb : BddAbove (Set.range fun i => v (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
  have hInfiniteNormEqBy : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm w y ∧ infiniteNorm w y ≤ B := by
    intro w
    unfold infiniteNorm
    constructor
    · have hb : BddAbove (Set.range fun i => w (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [y] using hB
      · simpa [y] using hinf w i
  have hfp : (∏ᶠ v : FinitePlace K, finiteNorm v y) = 1 := by
    simp only [hFinrankEqSubmodule, finprod_one]
  have hrel : relativeLogHeight y ≤ B ^ Module.finrank ℚ K := by
    unfold relativeLogHeight
    rw [hfp, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have hnn : ∀ w : InfinitePlace K, 0 ≤ infiniteNorm w y := fun w => by linarith [(hInfiniteNormEqBy w).1]
    gcongr with w hw <;>
      first | exact (hInfiniteNormEqBy w).2 | exact hnn w | (intro i _; exact pow_nonneg (hnn i) _)
  have hRelativeLogHeightIdentity : 0 < relativeLogHeight y := by
    unfold relativeLogHeight
    rw [hfp, mul_one]
    exact Finset.prod_pos (fun w _ => pow_pos (by linarith [(hInfiniteNormEqBy w).1]) _)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc Real.log (relativeLogHeight y) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log hRelativeLogHeightIdentity hrel
    _ = Module.finrank ℚ K * Real.log B := Real.log_pow _ _
    _ = Real.log B * Module.finrank ℚ K := mul_comm _ _


theorem oneBoundNormEmbeddingEq : NumberFieldFormHeightCondition_7 := by
  intro K _ _ n R x hR hx
  refine formHeightLeLog x (fun v i => oneBound_25 v (hx i).1) hR
    (fun w i => ?_)
  rw [← w.norm_embedding_eq]
  exact (hx i).2 w.embedding

end Arithmetic.Roth.Subspace
