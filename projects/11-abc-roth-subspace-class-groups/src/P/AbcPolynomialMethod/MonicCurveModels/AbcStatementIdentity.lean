import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial
import P.AbcPolynomialMethod.MonicCurveModels.ValueEqAlgebraMap
import P.AbcPolynomialMethod.MonicCurveModels.ChartSupport
import P.AbcPolynomialMethod.MonicCurveModels.LogBound
import P.AbcPolynomialMethod.MonicCurveModels.AbcStatementLeSupportCoeff
import P.AbcPolynomialMethod.MonicCurveModels.AevalIdentity

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

section HyperbolicUniformPointsCondition
variable [NumberField F]

private theorem abcStatementNonneg_2 (x : F) : 0 ≤ AbcStatement.ht x := by
  unfold AbcStatement.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abcStatementEqZero_2 : AbcStatement.ht (1 : F) = 0 := by
  unfold AbcStatement.ht; rw [Height.logHeight₁_one, zero_div]

private theorem abcStatementEqZero : AbcStatement.ht (0 : F) = 0 := by
  unfold AbcStatement.ht; rw [Height.logHeight₁_zero, zero_div]

private theorem abcStatementLeLog_3 (x y : F) : AbcStatement.ht (x + y) ≤
    Real.log 2 + AbcStatement.ht x + AbcStatement.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold AbcStatement.ht
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private theorem abcStatementBound_3 (x y : F) : AbcStatement.ht (x * y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  unfold AbcStatement.ht
  rw [← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

private theorem abcStatementIdentity_8 (x : F) : AbcStatement.ht x⁻¹ = AbcStatement.ht x := by
  unfold AbcStatement.ht; rw [Height.logHeight₁_inv]

private theorem abcStatementBound_11 (x y : F) : AbcStatement.ht (x / y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  rw [div_eq_mul_inv]
  have h := abcStatementBound_3 x y⁻¹
  rwa [abcStatementIdentity_8] at h

private theorem logLeOne : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem abcStatementLeN {n N : ℕ} (hn : n ≤ N) : AbcStatement.ht (n : F) ≤ N := by
  have h : AbcStatement.ht (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, abcStatementEqZero, le_refl]
    | succ n ih =>
      push_cast
      have h := abcStatementLeLog_3 (n : F) 1
      rw [abcStatementEqZero_2] at h
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := logLeOne
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

private theorem supportCoeffNonneg_4 (H : (subringInProof_4 F)[X]) : 0 ≤ supportCoeff_3 H := by
  unfold supportCoeff_3 hP
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abcStatementNonneg_2 _

private theorem abcStatementLeM {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k) (ha : a ≠ 0)
    {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ} (hB : ∀ k, AbcStatement.ht (c k) ≤ B k) {M : ℝ}
    (hM : 0 ≤ M)
    (pairInProof_27 : ∀ k l, k ≠ l → B k + B l ≤ M) : AbcStatement.ht (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, abcStatementEqZero_2]; exact hM
  · exact (abcStatementBound_11 _ _).trans ((add_le_add (hB j) (hB i)).trans (pairInProof_27 j i hij))

end HyperbolicUniformPointsCondition

private theorem mvPolynomialIdentity_21 {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) : MvPolynomial.eval (fun k => a * c k) G =
        a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hdegImpl]
  ring

private theorem liftEqH (H : (subringInProof_4 F)[X]) : lift F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : subringInProof_4 F →+* subringInProof_4 F) = RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [lift, e, Polynomial.map_id]
theorem abcStatementIdentity_4 [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (hvImpl : v ≤ N) (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    AbcStatement.ht (P j / P i) ≤ 2 * supportCoeff_3 (existsMatrixFull G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, valueImpl (existsMatrixFull G u v) 1 s t = 0 ∧
        AbcStatement.ht (P j / P i) ≤ 2 * supportCoeff_3 (existsMatrixFull G u v) + 3 * (N + 1) ^ 3 * (1 + AbcStatement.ht t) := by
  have hF : SubfieldWittVectorCondition 1 N (existsMatrixFull G (u : F) (v : F)) := chartSupport hH hc
  have hPolynomialDvdG : 0 ≤ supportCoeff_3 (existsMatrixFull G (u : F) (v : F)) := supportCoeffNonneg_4 _
  have hu' : AbcStatement.ht (u : F) ≤ N := abcStatementLeN hu
  have hv' : AbcStatement.ht (v : F) ≤ N := abcStatementLeN hvImpl
  have differentiableOnEqExp := logLeOne
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hvalImpl : ∀ a b d : F, valueImpl (existsMatrixFull G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ * MvPolynomial.eval
          ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := valueEqAlgebraMap_3 F G (u : F) (v : F) a b d
    simp only [liftEqH, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have hAddIdentity_182 : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  ·
    subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * supportCoeff_3 (existsMatrixFull G (u : F) (v : F)) + 3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine abcStatementLeM (c         := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [abcStatementEqZero, abcStatementEqZero_2]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have hDetDistinct : valueImpl (existsMatrixFull G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [hvalImpl, hAddIdentity_182, hPG, mul_zero]
      have hzy : AbcStatement.ht (z / P 1) ≤ supportCoeff_3 (existsMatrixFull G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, abcStatementEqZero]; positivity
        · rw [← inv_div, abcStatementIdentity_8]
          exact abcStatementLeSupportCoeff hF hz hDetDistinct
      have h2 : AbcStatement.ht (z / P 1 + v) ≤ 1 + (supportCoeff_3 (existsMatrixFull G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := abcStatementLeLog_3 (z / P 1) (v : F)
        linarith
      refine abcStatementLeM (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (supportCoeff_3 (existsMatrixFull G (u : F) (v : F)) + (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [abcStatementEqZero_2]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l existsDenCast
        fin_cases k <;> fin_cases l <;> simp at existsDenCast ⊢ <;> nlinarith
  ·
    right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : valueImpl (existsMatrixFull G (u : F) (v : F)) 1 s t = 0 := by
      rw [hvalImpl]
      have h := mvPolynomialIdentity_21 hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have hsbImpl := logBound_39 hF hst
    have subIff_4 := abcStatementNonneg_2 t
    have hsn := abcStatementNonneg_2 s
    have h0 : AbcStatement.ht (1 + u * s) ≤ 1 + N + AbcStatement.ht s := by
      have h1 := abcStatementLeLog_3 (1 : F) (u * s)
      have h2 := abcStatementBound_3 (u : F) s
      rw [abcStatementEqZero_2] at h1
      linarith
    have h2 : AbcStatement.ht (t + v * s) ≤ 1 + N + AbcStatement.ht t + AbcStatement.ht s := by
      have h1 := abcStatementLeLog_3 t (v * s)
      have h2 := abcStatementBound_3 (v : F) s
      linarith
    have hMBound : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have toIntegerInProof : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : AbcStatement.ht t ≤ (N + 1) ^ 3 * AbcStatement.ht t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * supportCoeff_3 (existsMatrixFull G (u : F) (v : F)) + 3 * (N + 1) ^ 3 * (1 + AbcStatement.ht t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + AbcStatement.ht t) :=
          mul_nonneg (by positivity) (by linarith)
      linarith
    refine abcStatementLeM hPc hx hi
      (B := ![1 + N + AbcStatement.ht s, AbcStatement.ht s, 1 + N + AbcStatement.ht t + AbcStatement.ht s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l existsDenCast
      fin_cases k <;> fin_cases l <;> simp at existsDenCast ⊢ <;> nlinarith

end ExplicitBounds.CurveHeights.SmoothEtaleChart
