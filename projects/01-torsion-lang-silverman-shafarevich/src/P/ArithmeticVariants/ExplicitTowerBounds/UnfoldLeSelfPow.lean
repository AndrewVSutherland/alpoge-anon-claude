import P.ArithmeticVariants.ExplicitTowerBounds.LogLeTower
import P.ArithmeticVariants.ExplicitTowerBounds.ElimSucc
import P.ArithmeticVariants.ExplicitTowerBounds.BoundedDegree

noncomputable section
namespace Arithmetic.PointsImpl
open NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveForm (Exceptional)
open AbcStatement (tower)

private theorem xLeTower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

private theorem finitePlaceBound_7 (E : ℕ → ℕ) (hQ : MvPolynomialCardCondition_8 E) {g n B : ℕ} (hn : n ≤ g) (hDerivativeIdentity_2 : g + 2 ≤ B)
    (algebraMapInProof_155 : E ((g + 2) ^ 2) ≤ B) (F : Type) [Field F] [NumberField F] (hT₀ : 0 ≤ sizeMvPolynomial (E ((g + 2) ^ 2)) F)
    (hB : 2 * Real.log (n + 1) + 2 * sizeMvPolynomial (E ((g + 2) ^ 2)) F ≤ sizeMvPolynomial B F) (x : Fin n → F) :
    Exceptional B x ∨ logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), PairForm.normFinrank w) +
      finrank ℚ F * sizeMvPolynomial B F := by
  by_cases hz : ∃ k, UnivGcdCondition.algebraMapIff x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, UnivGcdCondition.mvPolynomialNeZero_6 id, UnivGcdCondition.boundedDegreeMvPolynomial_11 (by omega) id, ?_⟩
      simpa [UnivGcdCondition.algebraMapIff] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, UnivGcdCondition.boundedDegreeMvPolynomial (by omega) i, by simpa [UnivGcdCondition.algebraMapIff] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨UnivGcdCondition.boundedDegreeMvPolynomial_11 (by nlinarith) _, UnivGcdCondition.boundedDegreeMvPolynomial_2 _⟩
      | some i => exact ⟨UnivGcdCondition.boundedDegreeMvPolynomial (by nlinarith) _, UnivGcdCondition.boundedDegreeMvPolynomial_2 _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (UnivGcdCondition.algebraMapIff x) UnivGcdCondition.elimInProof_33
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [UnivGcdCondition.algebraMapIff])
    (fun s k => by
      cases k with
      | none => simp [UnivGcdCondition.elimInProof_33, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [UnivGcdCondition.elimInProof_33, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | hallImpl
  · left
    obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hE
    exact ⟨H, hH0, UnivGcdCondition.boundedDegree boundedDegree_138 (by omega), hAevalIdentity_5⟩
  right
  obtain ⟨a, b, ha, hb, hlowImpl⟩ := UnivGcdCondition.existsCardGen x hz
  have hupImpl := hallImpl a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hupImpl
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), PairForm.normFinrank w
  set d := finrank ℚ F
  set T₀ := sizeMvPolynomial (E ((g + 2) ^ 2)) F
  set T := sizeMvPolynomial B F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => UnivGcdCondition.logNonneg_3 w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => UnivGcdCondition.logHeightCons_2 x i
  have hc := UnivGcdCondition.finrankBound_15 x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with hLogIdentity_17
  have hα0 : 0 ≤ α := one_div_nonneg.2 (by positivity)
  have hPowBound_88 : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [hLogIdentity_17, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hLogHeightIdentity_4 : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hPowBound_88 hY)
  have hLogNonneg : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with hLogIdentity_4
  have hK0 : 0 ≤ K := by positivity
  have hAddIdentity_21 : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have hOneIdentity_12 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have hidImpl : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [hidImpl]
    exact mul_le_mul_of_nonneg_left hAddIdentity_21 (by positivity)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [hLogIdentity_4]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

theorem unfoldLeSelfPow : TowerConditionTowerCondition_2 := by
  intro hS hValuationIff_3 hF g n hn F _ _ x
  beta_reduce
  have cardBaseChange := UnivGcdCondition.towerBoundInProof_9 g
  have hDerivativeIdentity_2 : g + 2 ≤ tower 3 (10 ^ 26 * (g + 1) ^ 30) := by
    refine le_trans ?_ (xLeTower 3 _)
    calc g + 2 ≤ 1 * (g + 1) ^ 30 + 1 * (g + 1) ^ 30 := by
          have := Nat.le_self_pow (by norm_num : 30 ≠ 0) (g + 1); omega
      _ ≤ 10 ^ 26 * (g + 1) ^ 30 := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hT₀ : 0 ≤ sizeMvPolynomial (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F := by
    obtain ⟨-, h⟩ := hS F
    obtain ⟨h1, h2, -⟩ := h (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1)
    rw [h2]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact finitePlaceBound_7 (fun g => tower 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1) (hValuationIff_3 hS _ hF) hn hDerivativeIdentity_2
    (by omega) F hT₀ (UnivGcdCondition.logLeTower hS hn F) x

end Arithmetic.PointsImpl
