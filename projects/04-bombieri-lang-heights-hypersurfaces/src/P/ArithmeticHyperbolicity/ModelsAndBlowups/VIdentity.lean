import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData

noncomputable section

namespace Arithmetic.Hyperbolic.Log.ZetaFrameTheory

theorem detIdentityNonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem conjIdentity_7 {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    conjIdentity l y B = ∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * adjugateEqPerm B p.2) := by
  simp only [conjIdentity, Fintype.sum_prod_type]

theorem detIdentity_47 {r N Q : ℕ} (y : Fin N → ℂ) (B : Fin r → Fin Q → ℂ) :
    detIdentity y * detIdentity (adjugateEqPerm B) = ∑ p : Fin N × (Fin r → Fin Q), ‖y p.1 * adjugateEqPerm B p.2‖ ^ 2 := by
  simp only [detIdentity, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem starRingEndLeMul {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    ‖conjIdentity l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ ^ 2) * (detIdentity y * detIdentity (adjugateEqPerm B)) := by
  rw [conjIdentity_7, detIdentity_47]
  calc ‖∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * adjugateEqPerm B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ * ‖y p.1 * adjugateEqPerm B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem linearIndependentInProof_15 (hG : DepLamAllDepData) {r Q : ℕ} {B : Fin r → Space Q}
    {α : Fin r → Fin Q} (h : adjugateEqPerm B α ≠ 0) : LinearIndependent ℂ B := by
  obtain ⟨hfac, hli, -⟩ := (hG Q r).1 B
  refine hli.1 ?_
  have hpos : 0 < detIdentity (adjugateEqPerm B) :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h) 2)
      (Finset.single_le_sum (f := fun β => ‖adjugateEqPerm B β‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ α))
  rw [← hfac] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

theorem linearIndependentInProof_7 (hG : DepLamAllDepData) {r N Q : ℕ}
    {c : Fin N → (Fin r → Fin Q) → ℂ} {y : Space N} {B : Fin r → Space Q}
    (h : conjIdentity c y B ≠ 0) : LinearIndependent ℂ B := by
  by_contra hind
  have hz : ∀ α, adjugateEqPerm B α = 0 := fun α =>
    by_contra fun hα => hind (linearIndependentInProof_15 hG hα)
  exact h (by simp [conjIdentity, hz])

theorem conjIdentityBound (hG : DepLamAllDepData) {n M Q : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℝ) :
    ∃ B' : ℝ, ∀ (y : Space (M + 1)) (mvPolynomialIffEval : Fin (n + 1) → Space Q) (v : Space (n + 1)) (z : ℂ),
      v 0 = 1 → (∀ i, conjIdentity (c i) y mvPolynomialIffEval = v i * z) →
      (∀ a α, ‖y a * adjugateEqPerm mvPolynomialIffEval α‖ ^ 2 ≤ B a α * detIdentity fun i => v i * z) →
      detIdentity y * cardEqT mvPolynomialIffEval ≤ B' * (‖conjIdentity (c 0) y mvPolynomialIffEval‖ ^ 2 * detIdentity v) ∧
        ‖conjIdentity (c 0) y mvPolynomialIffEval‖ ^ 2 * detIdentity v ≤ B' * (detIdentity y * cardEqT mvPolynomialIffEval) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y mvPolynomialIffEval v z hv0Impl hc hB
  obtain ⟨hfac, -, -⟩ := (hG Q (n + 1)).1 mvPolynomialIffEval
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : conjIdentity (c 0) y mvPolynomialIffEval = z := by rw [hc 0, hv0Impl, one_mul]
  have hValuationEqOne_3 : detIdentity (fun i => v i * z) = ‖z‖ ^ 2 * detIdentity v := by
    simp only [detIdentity, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : detIdentity y * detIdentity (adjugateEqPerm mvPolynomialIffEval) = ((n + 1).factorial : ℝ) * (detIdentity y * cardEqT mvPolynomialIffEval) := by
    rw [← hfac]; ring
  have hy := detIdentityNonneg y
  have transvectionInProof_6 : 0 ≤ cardEqT mvPolynomialIffEval := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [detIdentityNonneg (adjugateEqPerm mvPolynomialIffEval)]
  have hX : 0 ≤ ‖z‖ ^ 2 * detIdentity v := mul_nonneg (by positivity) (detIdentityNonneg v)
  rw [hz]
  constructor
  · have h1 : detIdentity y * detIdentity (adjugateEqPerm mvPolynomialIffEval) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|) * (‖z‖ ^ 2 * detIdentity v) := by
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
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
          (detIdentity y * detIdentity (adjugateEqPerm mvPolynomialIffEval)) := by
      rw [← hValuationEqOne_3, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => starRingEndLeMul (c i) y mvPolynomialIffEval
    calc ‖z‖ ^ 2 * detIdentity v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
            ((n + 1).factorial : ℝ)) * (detIdentity y * cardEqT mvPolynomialIffEval) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy transvectionInProof_6)

theorem vIdentity_45 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (y : Space N) {ι : Type} (B : ι → Space N) (hB : ∀ a, ∃ c, sumEqRange σ y c = B a) {V : Space N}
    (hV : V ∈ Submodule.span ℂ (Set.range B)) : ∃ c, sumEqRange σ y c = V := by
  induction hV using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hB a
  | zero => exact ⟨0, funext fun l => by simp [sumEqRange]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hx'
    exact ⟨c + c', funext fun l => by simp [sumEqRange, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, funext fun l => by simp [sumEqRange, Finset.mul_sum, mul_assoc]⟩

end Arithmetic.Hyperbolic.Log.ZetaFrameTheory
