module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth8
public import P.EffectiveHeightBounds.FormHeights.UnfoldEqSumBound

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem expFinrank_2 {n : ℕ} (α : Fin n → F) :
    Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) = relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hR : 0 < relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) := zero_lt_one.trans_le (relativeLogHeightCons α)
  have hh : (Module.finrank ℚ F : ℝ) * formHeight α = Real.log (relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F)) := by
    rw [formHeight, affineHeight]
    field_simp
  rw [hh, Real.exp_log hR]

theorem relativeLogHeightCons_5 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    |σ (α i)| ≤ relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  classical
  set x : Fin (n + 1) → F := Fin.cons 1 α with hx
  set w₀ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have ha : w₀ (α i) = |σ (α i)| := by
    rw [InfinitePlace.apply]
    simp
  have h1 : w₀ (α i) ≤ infiniteNorm w₀ x := by
    unfold infiniteNorm
    exact le_ciSup_of_le (Set.finite_range fun k => w₀ (x k)).bddAbove i.succ
      (by rw [hx, Fin.cons_succ])
  have h2 : infiniteNorm w₀ x ≤ infiniteNorm w₀ x ^ w₀.mult :=
    le_self_pow₀ (infiniteNormCons w₀ α) InfinitePlace.mult_ne_zero
  have h3 : infiniteNorm w₀ x ^ w₀.mult ≤ ∏ w : InfinitePlace F, infiniteNorm w x ^ w.mult := by
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => infiniteNorm w x ^ w.mult)
      (Finset.mem_univ w₀)]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (infiniteNormCons w₀ α)) _)
      (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infiniteNormCons w α))
  have h4 : ∏ w : InfinitePlace F, infiniteNorm w x ^ w.mult ≤ relativeLogHeight x := by
    unfold relativeLogHeight
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (infiniteNormCons w α)) _)
      (one_le_finprod fun v => finiteNormCons v α)
  rw [← ha]
  exact h1.trans (h2.trans (h3.trans h4))

theorem roundLeAdd (r : ℝ) : |(round r : ℝ)| ≤ |r| + 1 / 2 := by
  have h1 := abs_sub_abs_le_abs_sub (round r : ℝ) r
  have h2 := abs_sub_round r
  rw [abs_sub_comm] at h1
  linarith

theorem expFinrank : NumberFieldConsRoundCondition := by
  intro F _ _ n α σ q hq
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) = relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) :=
    expFinrank_2 α
  have hE1 : 1 ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) := by
    rw [hE]; exact relativeLogHeightCons α
  have hq1Impl : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  unfold arithmeticRoth_4
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [consRound, Fin.cons_zero]
    nlinarith
  · simp only [consRound, Fin.cons_succ]
    have h1 := roundLeAdd ((q : ℝ) * σ (α i))
    have h2 : |σ (α i)| ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) := by
      rw [hE]; exact relativeLogHeightCons_5 σ α i
    rw [abs_mul] at h1
    have h3 : |(q : ℝ)| * |σ (α i)| ≤ |(q : ℝ)| * Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith

end Arithmetic.Roth.Subspace
