import P.EffectiveHeightBounds.FormHeights.Kappa40
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem succBound_2 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

theorem infiniteNormNonneg (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem finiteNormNonneg (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem infiniteNormCons_4 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    infiniteNorm w x ≤ infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := succBound_2 (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold infiniteNorm
  simpa only [Fin.cons_succ] using h

theorem finiteNormCons_3 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    finiteNorm v x ≤ finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := succBound_2 (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold finiteNorm
  simpa only [Fin.cons_succ] using h

omit [NumberField K] in
private theorem infiniteNormCons (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold infiniteNorm
  simpa only [Fin.cons_zero, map_one] using h

private theorem finiteNormCons (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold finiteNorm
  simpa only [Fin.cons_zero, map_one] using h

theorem finitePlaceFiniteNorm {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v hvImpl => hvImpl.2
  refine hfin.subset fun v hvImpl => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply hvImpl
  refine le_antisymm ?_ (finiteNormCons v x)
  unfold finiteNorm
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem finitePlaceFiniteNorm_2 {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 x : Fin (n + 1) →
        K) := by
  by_cases hf : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => finiteNormNonneg v x) (finitePlaceFiniteNorm x)
      fun v => finiteNormCons_3 v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => finiteNormCons v x

theorem relativeLogHeightNonneg {n : ℕ} (x : Fin n → K) : 0 ≤ relativeLogHeight x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w x) _)
    (finprod_nonneg fun v => finiteNormNonneg v x)

private theorem relativeLogHeightCons {n : ℕ} (x : Fin n → K) : 1 ≤ relativeLogHeight (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infiniteNormCons w x))
    (one_le_finprod fun v => finiteNormCons v x)

theorem relativeLogHeightCons_3 {n : ℕ} (x : Fin n → K) : relativeLogHeight x ≤ relativeLogHeight (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNormNonneg w x) _)
      fun w _ => pow_le_pow_left₀ (infiniteNormNonneg w x) (infiniteNormCons_4 w x) _)
    (finitePlaceFiniteNorm_2 x) (finprod_nonneg fun v => finiteNormNonneg v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w _) _)

private theorem formHeightNonneg {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight l :=
  div_nonneg (Real.log_nonneg (relativeLogHeightCons l)) (Nat.cast_nonneg _)

theorem affineHeightLeFormHeight {n : ℕ} (l : Fin n → K) : affineHeight l ≤ formHeight l := by
  unfold formHeight affineHeight
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (relativeLogHeightNonneg l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (relativeLogHeightCons l)
  · exact Real.log_le_log h (relativeLogHeightCons_3 l)

theorem iSupNonnegUnfold : NumberFieldFinitePlaceCondition_8 := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => formHeightNonneg (L r), ?_, ?_,
    fun r => (affineHeightLeFormHeight (L r)).trans (by
      unfold listHeight
      exact le_ciSup (Finite.bddAbove_range fun r => formHeight (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end ExplicitBounds.SubspaceTheorem
