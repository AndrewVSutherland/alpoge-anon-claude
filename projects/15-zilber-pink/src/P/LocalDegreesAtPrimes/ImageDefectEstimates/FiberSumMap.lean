import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace LogFinrankLogCondition

theorem oneBound_219 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ maxEntryNatAbs t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold maxEntryNatAbs at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem existsMvPolynomialAeval {A : SubmoduleMaskElimMaskData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries}
    (hs : ∀ v, s ≠ N v) : C.E.subalgebraMvPolynomial ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.natDegreeNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinaryForms.Data.natDegreeNeEval, C.E.cast v, C.existsIsUnitFactorial v, intMatrixCast, PrimesMassTheory.existsIdealMvPolynomial, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem rangeLeDeg_2 (step : SubBigOperatorsTheory.DegLogCondition) (zero : SubBigOperatorsTheory.SubDegCondition_2) {A : SubmoduleMaskElimMaskData} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)
    (s : A.idealMvPowerSeries) (hp : E.subalgebraMvPolynomial ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.asIdealEqP ((E.sections (j + 1)).map (monomialRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (SubBigOperatorsTheory.subInProof_80 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem logBound_31 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end LogFinrankLogCondition

open LogFinrankLogCondition in
theorem fiberSumMap : SubBigOperatorsTheory.SupportMonomialCondition_3 → SubBigOperatorsTheory.RangeMatrixCondition → SubBigOperatorsTheory.SubDegCondition_2 → SubBigOperatorsTheory.DegLogCondition →
    SubBigOperatorsTheory.SubDegCondition_3 → SubBigOperatorsTheory.PrimesLogCondition_2 → LogFinrankLogCondition := by
  intro fiber sum zero step taylor gam A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := existsMvPolynomialAeval C hs
  have hR : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]
  have hx : (C.E.sumR : ℝ) = k * R := by exact_mod_cast hR
  rw [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.valueNonneg_4 (C.lab v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.sumR with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, logInProof_6, hk]
    simpa using hD
  · have rangeEqSub := rangeLeDeg_2 step zero C.E s hp (2 * C.E.sumR)
    have hw : A.B.toGaussianGeometry.IsStepGenerated (C.E.sections (2 * C.E.sumR)) :=
      (C.E.submoduleSystem_2 (fun v => (C.E.fin v).2) (2 * C.E.sumR) (2 * C.E.sumR)).2
    have aevalIdentity_6 := taylor A s (2 * C.E.sumR) (C.E.sections (2 * C.E.sumR)) hw
    have idealIdentity := gam A C.E (2 * C.E.sumR) ∅ h1 (by omega)
    simp only [C.lab, C.diteEqLeftConstEq, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at idealIdentity
    unfold SubBigOperatorsTheory.subInProof_80 at rangeEqSub
    push_cast at rangeEqSub aevalIdentity_6 idealIdentity
    rw [hx] at rangeEqSub aevalIdentity_6 idealIdentity
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hNeInProof
      rw [not_nonempty_iff] at hNeInProof
      simp [BinaryForms.Data.sumR] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (oneBound_219 (C.E.one v)).trans (C.diteEqLeftConstEq ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have hl2Impl := Real.log_two_gt_d9
    have differentiableOnEqExp := logBound_31 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold logInProof_6
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
