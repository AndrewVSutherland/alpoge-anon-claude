module
public import P.EffectiveHeightBounds.FormHeights.NumberFieldLinearIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem unfoldLeCiSupLe_2 {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ arithmeticRoth_4 x :=
  Finite.le_ciSup_of_le (f := fun j => |(x j : ℝ)|) i le_rfl

private theorem oneBound_458 {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) : 1 ≤ arithmeticRoth_4 x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x j : ℝ)| := by
    have : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
    exact_mod_cast this
  exact h1.trans (unfoldLeCiSupLe_2 x j)

private theorem oneLeMul_10 {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) :
    1 ≤ (n : ℝ) * arithmeticRoth_4 x := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hx
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne')
  exact one_le_mul_of_one_le_of_one_le hn (oneBound_458 hx)

private theorem infiniteNormNonneg {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) : 0 ≤ infiniteNorm w y :=
  Real.iSup_nonneg fun i => apply_nonneg w (y i)

private theorem finiteNormNonneg {m : ℕ} (v : FinitePlace K) (y : Fin m → K) : 0 ≤ finiteNorm v y :=
  Real.iSup_nonneg fun i => apply_nonneg v (y i)

private theorem infiniteNormCons {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) :
    1 ≤ infiniteNorm w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem finiteNormCons {m : ℕ} (v : FinitePlace K) (y : Fin m → K) :
    1 ≤ finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem infiniteNormCons_8 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) (i : Fin m) :
    w (y i) ≤ infiniteNorm w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => w ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem finiteNormCons_7 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) (i : Fin m) :
    v (y i) ≤ finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => v ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem infiniteNormCons_5 {n : ℕ} (w : InfinitePlace K) (α : Fin n → K) {x : Fin n → ℤ}
    (hx : x ≠ 0) :
    infiniteNorm w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      (n * arithmeticRoth_4 x) * infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc := oneLeMul_10 hx
  have hM := infiniteNormCons w α
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact one_le_mul_of_one_le_of_one_le hc hM
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    calc w (∑ i, α i * (x i : K)) ≤ ∑ i, w (α i * (x i : K)) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin n, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) * arithmeticRoth_4 x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_mul, InfinitePlace.map_intCast, Int.norm_eq_abs]
        exact mul_le_mul (infiniteNormCons_8 w α i) (unfoldLeCiSupLe_2 x i) (abs_nonneg _)
          (infiniteNormNonneg _ _)
      _ = (n * arithmeticRoth_4 x) * infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem finiteNormCons_4 {n : ℕ} (v : FinitePlace K) (α : Fin n → K) (x : Fin n → ℤ) :
    finiteNorm v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      finiteNorm v (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hvImpl : IsNonarchimedean (v : K → ℝ) := fun a b => FinitePlace.add_le v a b
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact finiteNormCons v α
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    refine (IsNonarchimedean.apply_sum_univ_le hvImpl).trans (Real.iSup_le (fun i => ?_)
      (finiteNormNonneg _ _))
    have hxi : v ((x i : ℤ) : K) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a) hvImpl
    rw [map_mul]
    calc v (α i) * v ((x i : ℤ) : K) ≤ v (α i) * 1 :=
          mul_le_mul_of_nonneg_left hxi (apply_nonneg v _)
      _ ≤ finiteNorm v (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [mul_one]
        exact finiteNormCons_7 v α i

private theorem finitePlaceFiniteNorm {m : ℕ} (y : Fin m → K) :
    (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (finiteNormCons v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → K) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

private theorem relativeLogHeightCons_4 {m : ℕ} (y : Fin m → K) :
    0 < relativeLogHeight (Fin.cons 1 y : Fin (m + 1) → K) := by
  unfold relativeLogHeight
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos ?_ _) ?_
  · exact lt_of_lt_of_le zero_lt_one (infiniteNormCons w y)
  · exact lt_of_lt_of_le zero_lt_one (one_le_finprod fun v => finiteNormCons v y)

private theorem relativeLogHeightCons_6 {n : ℕ} (α : Fin n → K) {x : Fin n → ℤ} (hx : x ≠ 0) :
    relativeLogHeight (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      ((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ K * relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc : 0 ≤ (n : ℝ) * arithmeticRoth_4 x := zero_le_one.trans (oneLeMul_10 hx)
  unfold relativeLogHeight
  have hExpBound_8 : (∏ w : InfinitePlace K,
      infiniteNorm w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult) ≤
      ((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ K *
        ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
    calc (∏ w : InfinitePlace K,
          infiniteNorm w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult)
        ≤ ∏ w : InfinitePlace K,
          ((n * arithmeticRoth_4 x) * infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNormNonneg _ _) _)
            (fun w _ => pow_le_pow_left₀ (infiniteNormNonneg _ _) (infiniteNormCons_5 w α hx) _)
      _ = ((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
        rw [Finset.prod_congr rfl fun w _ => mul_pow _ _ _, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hfin : (∏ᶠ v : FinitePlace K,
      finiteNorm v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K)) ≤
      ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 α : Fin (n + 1) → K) :=
    finprod_le_finprod₀ (finitePlaceFiniteNorm _) (fun v => finiteNormNonneg _ _)
      (finitePlaceFiniteNorm _) (fun v => finiteNormCons_4 v α x)
  calc _ ≤ (((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 α : Fin (n + 1) → K) :=
        mul_le_mul hExpBound_8 hfin (finprod_nonneg fun v => finiteNormNonneg _ _)
          (mul_nonneg (pow_nonneg hc _)
            (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg _ _) _))
    _ = _ := by ring

theorem finrankCastPos_5 : NumberFieldFormHeightCondition_8 := by
  intro F _ _ n α x hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hc : (0 : ℝ) < n * arithmeticRoth_4 x := zero_lt_one.trans_le (oneLeMul_10 hx)
  have hA := relativeLogHeightCons_4 (K := F) α
  have hB := relativeLogHeightCons_4 (K := F) ![∑ i, α i * (x i : F)]
  unfold formHeight affineHeight
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  calc Real.log (relativeLogHeight (Fin.cons 1 ![∑ i, α i * (x i : F)] : Fin (1 + 1) → F))
      ≤ Real.log (((n : ℝ) * arithmeticRoth_4 x) ^ Module.finrank ℚ F *
          relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F)) :=
        Real.log_le_log hB (relativeLogHeightCons_6 α hx)
    _ = Real.log (relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F)) +
          Real.log ((n : ℝ) * arithmeticRoth_4 x) * Module.finrank ℚ F := by
        rw [Real.log_mul (pow_ne_zero _ hc.ne') hA.ne', Real.log_pow]
        ring

end Arithmetic.Roth.Subspace
