import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

noncomputable section

namespace Arithmetic.Hyperbolic.ZetaFrameTheory

open Arithmetic.Hyperbolic

theorem detIdentityNonneg_5 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem conjIdentity_7 {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    conjIdentity l y B = ∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * adjugateEqPerm B p.2) := by
  simp only [conjIdentity, Fintype.sum_prod_type]

theorem detIdentity_47 {k N : ℕ} (y : Fin N → ℂ) (B : Fin k → Fin N → ℂ) :
    detIdentity y * detIdentity (adjugateEqPerm B) = ∑ p : Fin N × (Fin k → Fin N), ‖y p.1 * adjugateEqPerm B p.2‖ ^ 2 := by
  simp only [detIdentity, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem starRingEndLeMul {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    ‖conjIdentity l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ ^ 2) * (detIdentity y * detIdentity (adjugateEqPerm B)) := by
  rw [conjIdentity_7, detIdentity_47]
  calc ‖∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * adjugateEqPerm B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ * ‖y p.1 * adjugateEqPerm B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem linearIndependentInProof_7 (hG : DepLamAllDepData) {n M : ℕ}
    {c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ} {y : Space (M + 1)}
    {mvPolynomialIffEval : Fin (n + 1) → Space (M + 1)}
    (h : conjIdentity c y mvPolynomialIffEval ≠ 0) : LinearIndependent ℂ mvPolynomialIffEval := by
  obtain ⟨hfac, hli, -⟩ := (hG (M + 1) (n + 1)).1 mvPolynomialIffEval
  by_contra hind
  have hg : cardEqT mvPolynomialIffEval ≤ 0 := not_lt.mp fun h' => hind (hli.mp h')
  have hm : detIdentity (adjugateEqPerm mvPolynomialIffEval) = 0 := by
    refine le_antisymm ?_ (detIdentityNonneg_5 _)
    rw [← hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hg
  have hz : ∀ α, adjugateEqPerm mvPolynomialIffEval α = 0 := by
    intro α
    unfold detIdentity at hm
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hm α
      (Finset.mem_univ _)
    simpa using this
  exact h (by simp [conjIdentity, hz])

theorem conjIdentityBound (hG : DepLamAllDepData) {n M : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℝ) :
    ∃ B' : ℝ, ∀ (y : Space (M + 1)) (mvPolynomialIffEval : Fin (n + 1) → Space (M + 1)) (v : Space (n + 1))
      (z : ℂ),
      v 0 = 1 → (∀ i, conjIdentity (c i) y mvPolynomialIffEval = v i * z) →
      (∀ a α, ‖y a * adjugateEqPerm mvPolynomialIffEval α‖ ^ 2 ≤ B a α * detIdentity fun i => v i * z) →
      detIdentity y * cardEqT mvPolynomialIffEval ≤ B' * (‖conjIdentity (c 0) y mvPolynomialIffEval‖ ^ 2 * detIdentity v) ∧
        ‖conjIdentity (c 0) y mvPolynomialIffEval‖ ^ 2 * detIdentity v ≤ B' * (detIdentity y * cardEqT mvPolynomialIffEval) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y mvPolynomialIffEval v z hv0Impl hc hB
  obtain ⟨hfac, -, -⟩ := (hG (M + 1) (n + 1)).1 mvPolynomialIffEval
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : conjIdentity (c 0) y mvPolynomialIffEval = z := by rw [hc 0, hv0Impl, one_mul]
  have hValuationEqOne_3 : detIdentity (fun i => v i * z) = ‖z‖ ^ 2 * detIdentity v := by
    simp only [detIdentity, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : detIdentity y * detIdentity (adjugateEqPerm mvPolynomialIffEval) = ((n + 1).factorial : ℝ) * (detIdentity y * cardEqT mvPolynomialIffEval) := by
    rw [← hfac]; ring
  have hy := detIdentityNonneg_5 y
  have transvectionInProof_6 : 0 ≤ cardEqT mvPolynomialIffEval := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [detIdentityNonneg_5 (adjugateEqPerm mvPolynomialIffEval)]
  have hX : 0 ≤ ‖z‖ ^ 2 * detIdentity v := mul_nonneg (by positivity) (detIdentityNonneg_5 v)
  rw [hz]
  constructor
  · have h1 : detIdentity y * detIdentity (adjugateEqPerm mvPolynomialIffEval) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|) * (‖z‖ ^ 2 * detIdentity v) := by
      rw [detIdentity_47, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [hValuationEqOne_3]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc detIdentity y * cardEqT mvPolynomialIffEval ≤ ((n + 1).factorial : ℝ) * (detIdentity y * cardEqT mvPolynomialIffEval) :=
          le_mul_of_one_le_left (mul_nonneg hy transvectionInProof_6) hK
      _ = detIdentity y * detIdentity (adjugateEqPerm mvPolynomialIffEval) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : detIdentity (fun i => v i * z) = ∑ i, ‖conjIdentity (c i) y mvPolynomialIffEval‖ ^ 2 := by simp only [detIdentity, hc]
    have h2 : ‖z‖ ^ 2 * detIdentity v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2)      *
          (detIdentity y * detIdentity (adjugateEqPerm mvPolynomialIffEval)) := by
      rw [← hValuationEqOne_3, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => starRingEndLeMul (c i) y mvPolynomialIffEval
    calc ‖z‖ ^ 2 * detIdentity v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖        ^ 2) *
            ((n + 1).factorial : ℝ)) * (detIdentity y * cardEqT mvPolynomialIffEval) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy transvectionInProof_6)

end Arithmetic.Hyperbolic.ZetaFrameTheory
