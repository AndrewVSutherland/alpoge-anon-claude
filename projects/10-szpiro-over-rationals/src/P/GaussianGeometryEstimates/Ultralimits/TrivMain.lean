module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {k : ℕ}

structure RangeHeightNormTrivData (d : ArakelovDegree A) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  existsIsUnitFactorial : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, radius (E.z v).shiftByNegFirstMoment = n₀

variable {E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

namespace RangeHeightNormTrivData

theorem rangeIdentity_8 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.u, h.existsIsUnitFactorial]

theorem existsMvPolynomialAeval (h : RangeHeightNormTrivData d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.subalgebraMvPolynomial (atTopElim p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.natDegreeNeEval v (atTopElim p) = p.1 + (v : ℕ) * p.2 := by simp [BinaryForms.Data.natDegreeNeEval, E.cast, h.existsIsUnitFactorial, intMatrixCast, atTopElim]
  rw [this]
  positivity

theorem logLeFinrank_4 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSuppCondition C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (isRelPrimeBind : IsCoprime p.1 p.2) : ∑ v, A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) ≤
      A.mvPolynomialInProof_4 p.1 (E.ringHomBound (atTopElim p)) (E.z 0) +
        k * (ht p * n₀ * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment + logInProof_7 C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range isRelPrimeBind (h.existsMvPolynomialAeval h₁ h₂) (by simp [ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.rangeIdentity_8 0]
  simpa [mul_add] using tail

theorem trivEqAdd (h : RangeHeightNormTrivData d E ρ D₀ n₀) : ∑ v, d.suppLog (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.trivIdentity, h.height]
end RangeHeightNormTrivData

theorem logIdentity_129 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem logIdentity_135 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]

theorem maxEqZero_2 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))

theorem RangeHeightNormTrivData.fin (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSuppCondition C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * radius (E.ringHomBound (atTopElim (u, 1))).shiftByNegFirstMoment ^ 2 - k * (Real.log u * n₀ * radius (E.ringHomBound (atTopElim (u, 1))).shiftByNegFirstMoment) +
      d.D (E.ringHomBound (atTopElim (u, 1))) - (k + 1) * D₀ - (k + 1) * logInProof_7 C (k + 1) ρ E.H ≤
    A.mvPolynomialInProof_4 u (E.ringHomBound (atTopElim (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.existsMvPolynomialAeval h₁ one_pos)
    (by simp [ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv])).1
  have expIdentityMemSubalgebra := h.logLeFinrank_4 hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have hMaxIdentity_3 : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [logIdentity_129 (by omega)]
      exact maxEqZero_2 (by omega) (by rw [h.rangeIdentity_8]; simp)
  rw [hMaxIdentity_3, h.trivEqAdd, d.trivIdentity] at main
  rw [logIdentity_129 (by omega)] at main expIdentityMemSubalgebra
  linarith

theorem RangeHeightNormTrivData.degreeOfLeN (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSuppCondition C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * radius (E.ringHomBound (atTopElim (1, u))).shiftByNegFirstMoment ^ 2 - k * (Real.log u * n₀ * radius (E.ringHomBound (atTopElim (1, u))).shiftByNegFirstMoment) +
      d.D (E.ringHomBound (atTopElim (1, u))) - (k + 1) * D₀ - (k + 1) * logInProof_7 C (k + 1) ρ E.H ≤
    d.logBound_16 (E.ringHomBound (atTopElim (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.existsMvPolynomialAeval one_pos h₂)
    (by simp [ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv])).2.2 0 (by rw [h.existsIsUnitFactorial, Matrix.one_fin_two]; simp) (by simp; omega)
  have expIdentityMemSubalgebra := h.logLeFinrank_4 hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.mvPolynomialInProof_4 1 (E.ringHomBound (atTopElim (1, u))) (E.z 0) = 0 := by
    simpa using ArithmeticGaussianGeometry.mvPolynomialLog one_ne_zero (E.ringHomBound (atTopElim (1, u))) (E.z 0)
  have hMaxIdentity_3 : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v hvImpl => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 hvImpl).2 (Fin.ext e)
        omega
      rw [logIdentity_135 (by omega)]
      exact maxEqZero_2 (by omega) (by rw [h.rangeIdentity_8]; nlinarith)
  rw [hMaxIdentity_3, h.trivEqAdd, d.trivIdentity] at main
  rw [logIdentity_135 (by omega)] at main expIdentityMemSubalgebra
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main expIdentityMemSubalgebra
  linarith

end ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
