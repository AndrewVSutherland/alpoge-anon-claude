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

private theorem mvPolynomialEqZero_81 (y z : A.M.F) : A.mvPolynomialInProof_4 1 y z = 0 := by
  have h0 : ∀ ℓ : Nat.Primes, A.logPadicValInt ℓ 1 y z = 0 := fun ℓ => by
    simp only [ArithmeticGaussianGeometry.logPadicValInt, padicValInt.one, Nat.cast_zero, RadialMetricAction.valueEqZero_3, GeometryPlace.integralIdentityEq, GeometryPlace.valueEqZero_16,
      mul_zero]
  simp only [ArithmeticGaussianGeometry.mvPolynomialInProof_4, h0, finsum_zero]

namespace RangeHeightNormTrivData

theorem rangeIdentity_8 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.u, h.existsIsUnitFactorial v]

theorem existsMvPolynomialAeval (h : RangeHeightNormTrivData d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.subalgebraMvPolynomial (atTopElim p) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : ((p.1 : ℤ) : ℚ) = 0 := congrArg Prod.fst h0
    exact h₁.ne' (by exact_mod_cast h1)
  · have pos : (0 : ℤ) < p.1 + (v : ℕ) * p.2 := by positivity
    have hq : (0 : ℚ) < p.1 + (v : ℕ) * p.2 := by exact_mod_cast pos
    simpa [BinaryForms.Data.natDegreeNeEval, E.cast v, h.existsIsUnitFactorial v, atTopElim] using hq.ne'

theorem logLeFinrank_4 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSuppCondition C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (isRelPrimeBind : IsCoprime p.1 p.2) : ∑ v, A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) ≤
      A.mvPolynomialInProof_4 p.1 (E.ringHomBound (atTopElim p)) (E.z 0) +
        k * (ht p * n₀ * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment + logInProof_7 C (k + 1) ρ E.H) := by
  obtain ⟨-, powNeZero, -⟩ := hF E ρ p (.triv A) h.range isRelPrimeBind (h.existsMvPolynomialAeval h₁ h₂) (by simp [ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h.rangeIdentity_8 0 p]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  gcongr
  refine (Finset.sum_le_sum fun v _ => (powNeZero v).trans_eq (by rw [h.norm v])).trans_eq ?_
  simp [Finset.card_erase_of_mem, mul_add]

theorem trivEqAdd (h : RangeHeightNormTrivData d E ρ D₀ n₀) : ∑ v, d.suppLog (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.trivIdentity, h.height]
end RangeHeightNormTrivData

theorem logIdentity_129 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by
  simp [ht, max_eq_left hu]
theorem logIdentity_135 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by
  simp [ht, max_eq_right hu]

theorem maxEqZero_2 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  have le : (u : ℝ) ≤ |(m : ℝ)| := (by exact_mod_cast hm : ((u : ℤ) : ℝ) ≤ m).trans (le_abs_self _)
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log pos le))

theorem RangeHeightNormTrivData.fin (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSuppCondition C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * radius (E.ringHomBound (atTopElim (u, 1))).shiftByNegFirstMoment ^ 2 - k * (Real.log u * n₀ * radius (E.ringHomBound (atTopElim (u, 1))).shiftByNegFirstMoment) +
      d.D (E.ringHomBound (atTopElim (u, 1))) - (k + 1) * D₀ - (k + 1) * logInProof_7 C (k + 1) ρ E.H ≤
    A.mvPolynomialInProof_4 u (E.ringHomBound (atTopElim (u, 1))) (E.z 0) := by
  have hu1 : 1 ≤ u := by omega
  have h₁ : (0 : ℤ) < ((u : ℤ), (1 : ℤ)).1 := by
    simp only
    omega
  have isRelPrimeBind : IsCoprime ((u : ℤ), (1 : ℤ)).1 ((u : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  obtain ⟨low, -, -⟩ := hF E ρ ((u : ℤ), 1) (.triv A) h.range isRelPrimeBind (h.existsMvPolynomialAeval h₁ one_pos)
    (by simp [ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv])
  have up := h.logLeFinrank_4 hF h₁ one_pos isRelPrimeBind
  have hMaxIdentity_3 : ∑ v, max (ht ((u : ℤ), 1) - Real.log |((E.u v ((u : ℤ), 1) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [logIdentity_129 hu1, h.rangeIdentity_8]
      exact maxEqZero_2 hu1 (by simp)
  rw [hMaxIdentity_3, h.trivEqAdd, d.trivIdentity, logIdentity_129 hu1] at low
  rw [logIdentity_129 hu1] at up
  linarith

theorem RangeHeightNormTrivData.degreeOfLeN (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSuppCondition C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * radius (E.ringHomBound (atTopElim (1, u))).shiftByNegFirstMoment ^ 2 - k * (Real.log u * n₀ * radius (E.ringHomBound (atTopElim (1, u))).shiftByNegFirstMoment) +
      d.D (E.ringHomBound (atTopElim (1, u))) - (k + 1) * D₀ - (k + 1) * logInProof_7 C (k + 1) ρ E.H ≤
    d.logBound_16 (E.ringHomBound (atTopElim (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have hu1 : 1 ≤ u := by omega
  have h₂ : (0 : ℤ) < ((1 : ℤ), (u : ℤ)).2 := by
    simp only
    omega
  have isRelPrimeBind : IsCoprime ((1 : ℤ), (u : ℤ)).1 ((1 : ℤ), (u : ℤ)).2 := isCoprime_one_left
  have g0Impl : E.existsIsUnitFactorial 0 = 1 := by rw [h.existsIsUnitFactorial, Matrix.one_fin_two]; simp
  obtain ⟨-, -, valuationSubringInProof_10⟩ := hF E ρ ((1 : ℤ), u) (.triv A) h.range isRelPrimeBind (h.existsMvPolynomialAeval one_pos h₂)
    (by simp [ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv])
  have low := valuationSubringInProof_10 0 g0Impl (by simp only [Int.natAbs_one, Int.natAbs_natCast]; omega)
  have up := h.logLeFinrank_4 hF one_pos h₂ isRelPrimeBind
  have hMaxIdentity_3 : ∑ v with v ≠ 0, max (ht ((1 : ℤ), (u : ℤ)) - Real.log |((E.u v ((1 : ℤ), u) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v hvImpl => by
      have v1 : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 hvImpl).2 (Fin.ext (by simp [e]))
        omega
      rw [logIdentity_135 hu1, h.rangeIdentity_8]
      exact maxEqZero_2 hu1 (by simp only; nlinarith)
  have x : ((((1 : ℤ), (u : ℤ)).2 : ℚ) / (((1 : ℤ), (u : ℤ)).1 : ℚ)) = (u : ℚ) := by simp
  rw [hMaxIdentity_3, h.trivEqAdd, d.trivIdentity, logIdentity_135 hu1, x] at low
  rw [logIdentity_135 hu1, mvPolynomialEqZero_81] at up
  linarith

end ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
