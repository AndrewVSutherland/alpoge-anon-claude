module

public import P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

namespace AddSelfDivTwoLeEdivOfMulLeTheory

noncomputable def surjectiveIffValuation (p : ℤ × ℤ) : EuclideanPlane := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem injectiveInProof_44 : Function.Injective surjectiveIffValuation := by
  intro p q hpq
  have h0 := congrArg (· 0) hpq
  have h1 := congrArg (· 1) hpq
  simp only [surjectiveIffValuation, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0 h1
  have e1 : (p.1 : ℝ) = q.1 := by linarith
  have e2 : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem distEqPow_9 (p q : ℤ × ℤ) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [surjectiveIffValuation, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Real.dist_eq, sq_abs]
  ring

theorem distLeAdd_37 (p q : ℤ × ℤ) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  rw [distEqPow_9, Real.sqrt_le_iff]
  push_cast
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, h2]
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem distLeM {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) ≤ m := by
  have e1 : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans e1
  rw [distEqPow_9, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_self_le_mul_self (abs_nonneg _) e1, mul_self_le_mul_self (abs_nonneg _) e2]

theorem distEqM {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) = m := by
  have e1 : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [distEqPow_9, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), e1, e2,
    add_self_div_two, Real.sqrt_sq (Nat.cast_nonneg m)]

def evalEqUniv (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem edivLeEdivLe (hh : 0 < h) {t t' : ℤ} (httImpl : t ≤ t') : evalEqUniv h s t ≤ evalEqUniv h s t' := by
  unfold evalEqUniv
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem mBound_11 (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ evalEqUniv h s t := by
  have : (0 : ℤ) ≤ s := by positivity
  exact Int.le_ediv_of_mul_le (by omega) (by linarith)

theorem mBound_6 (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : evalEqUniv h s t ≤ m := by
  have : (s : ℤ) < h := by exact_mod_cast hs
  exact Int.lt_add_one_iff.mp
    (Int.ediv_lt_of_lt_mul (by omega) (show t + 2 * s < (m + 1) * (2 * h) by linarith))

theorem rangeEqOne_4 (hh : 0 < h) (t : ℤ) :
    ∑ s ∈ range h, |evalEqUniv h s t - evalEqUniv h s (t + 2)| = 1 := by
  have e : ∀ s, evalEqUniv h s (t + 2) = evalEqUniv h (s + 1) t := fun s => by
    unfold evalEqUniv; congr 1; push_cast; ring
  have mono : ∀ s, evalEqUniv h s t ≤ evalEqUniv h (s + 1) t := fun s =>
    Int.ediv_le_ediv (by omega) (by push_cast; omega)
  rw [Finset.sum_congr rfl fun s _ => by
    rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono s))]]
  refine (Finset.sum_range_sub (fun s => evalEqUniv h s t) h).trans ?_
  show evalEqUniv h h t - evalEqUniv h 0 t = 1
  unfold evalEqUniv
  rw [show t + 2 * (h : ℤ) = t + 1 * (2 * h) by ring, Int.add_mul_ediv_right _ _ (by omega)]
  simp

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (evalEqUniv h s p.1, evalEqUniv h s p.2)

def MatrixTranslateIsSymmPhaseCases (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem MatrixTranslateIsSymmPhaseCases.distLeLam_2 (hh : 0 < h) {p q : ℤ × ℤ} (hpq : MatrixTranslateIsSymmPhaseCases p q) :
    ∑ s ∈ range h, dist (surjectiveIffValuation (box h s p)) (surjectiveIffValuation (box h s q)) ≤ √2 / 2 := by
  refine (Finset.sum_le_sum fun s _ => distLeAdd_37 _ _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Int.cast_sum, Finset.sum_add_distrib]
  rcases hpq with rfl | rfl <;> simp [box, rangeEqOne_4 hh]

theorem logBound_8 (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, MatrixTranslateIsSymmPhaseCases (p w) (q w) ∨ MatrixTranslateIsSymmPhaseCases (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (surjectiveIffValuation (box h s (p w))) (surjectiveIffValuation (box h s (q w)))
      ≤ √2 / (2 * h) * ∑ w, load w := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have key : ∑ s ∈ range h, ∑ w, load w * dist (surjectiveIffValuation (box h s (p w))) (surjectiveIffValuation (box h s (q w)))
      ≤ ∑ s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    rw [Finset.sum_comm, Finset.sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ ∑ w, load w * (√2 / 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hl w)
          rcases hpq w with h' | h'
          · exact h'.distLeLam_2 hh
          · simpa only [dist_comm] using h'.distLeLam_2 hh
      _ = h * (√2 / (2 * h) * ∑ w, load w) := by rw [← Finset.sum_mul]; field_simp
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') key
  exact ⟨s, mem_range.1 hs, hle⟩

end AddSelfDivTwoLeEdivOfMulLeTheory

end GridTensorNetworks

end ArithmeticProofFramework
