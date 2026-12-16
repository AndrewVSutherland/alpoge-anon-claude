import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesLogCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesLogCondition_4
variable {A : SubmoduleMaskElimMaskData} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

theorem finInProof_5 (e : ℕ) : A.B.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem imageSubset (h₀ : E.subalgebraMvPolynomial (0, 1)) : A.RangeStepCondition (E.ringHomBound (0, 1)) := by
  rw [← E.stepIdentityUnusedVariablesEq h₀]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinaryForms.Data.stepIdentity_4, E.isSaturatedIdentity _ h₀.1]
  exact SubmoduleSystem.GeneratedBy.map _ (E.submoduleSystem_2 (fun v => (E.fin v).2) _ _).1

theorem onePointInfty (h₀ : E.subalgebraMvPolynomial (0, 1)) : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) E.sumR :=
  E.stepIdentityUnusedVariablesEq h₀ ▸ E.onePointInfty h₀.1

theorem oneBound_4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.existsIsUnitFactorial v = 0 := by
    ext i j
    have : (E.existsIsUnitFactorial v i j).natAbs ≤ maxEntryNatAbs (E.existsIsUnitFactorial v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem logBound_9 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * lamBinEntropy (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hHImpl : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hHImpl
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [lamBinEntropy]
  push_cast at this ⊢
  linarith

theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.asIdealEqP (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.asIdealEqP (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end PrimesLogCondition_4

open PrimesLogCondition_4 in
theorem imageSubsetLhs (stepsInProof : PrimesToRealCondition) (midInProof_2 : LogDegCondition_2) (hclosedInProof : IocStepCondition) : PrimesLogCondition_4 := by
  intro A k E h₀ s
  have hD := hclosedInProof A _ E.sumR (imageSubset E h₀) (onePointInfty E h₀)
  have lhs : ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ := by
    simp only [rangeToReal, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.valueNonneg_4 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : A.D (E.ringHomBound (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR),
        ∑ ℓ ∈ s, (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) + A.asIdealEqP ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) +
            4 * lamBinEntropy (4 * E.sumR) := fun e he => by
      have step := stepsInProof A E h₀ s e
      have powLeAdd : lamBinEntropy (2 * e + 2) ≤ lamBinEntropy (4 * E.sumR) := monotoneInProof_4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) =
        A.dg.deg (E.sections 0) - A.dg.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), A.asIdealEqP ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) =
        -A.D (E.ringHomBound (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := midInProof_2 A E (2 * E.sumR) (by omega) hR
    rw [Finset.sum_neg_distrib] at gam
    have top := A.dg.nonpos _ (finInProof_5 E 0)
    have hH := oneBound_4 E hR
    have powLeAdd := logBound_9 hR hH
    have differentiableOnEqExp : 0 ≤ Real.log (2 * E.H * E.sumR) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.sumR := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) := mul_nonneg (by positivity) differentiableOnEqExp
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
