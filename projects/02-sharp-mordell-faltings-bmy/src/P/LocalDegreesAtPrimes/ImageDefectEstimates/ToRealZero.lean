import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesRelCondition
import P.LocalDegreesAtPrimes.ImageDefectEstimates.FinCoeInjective

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace NeTopOfTsumNeTopCardIocTheory
variable {A : SubmoduleMaskElimMaskData} {k : ℕ}

theorem topDistinct_3 (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 e) (E.sections e) ≠ ⊤ := by
  have sum := A.dg.summable (PadicValIntPureTheory.ev 0 e) (E.sections e) (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem stepBoundInProof_39 (primeCharP : PadicValIntENNRealTheory.PrimesRelCondition) (E : A.B.SupportMonomialDataMatrixDegData k) {s u : A.idealMvPowerSeries} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.subalgebraMvPolynomial (0, 1)) (h1 : E.subalgebraMvPolynomial ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.relToReal_2 ℓ (u ^ G) ((E.ringHomBound (0, 1)).step a) ((E.ringHomBound ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      PadicValIntENNRealTheory.rangeToReal A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.relToReal_2 ℓ (u ^ G) ((E.ringHomBound (0, 1)).step a)
    ((E.ringHomBound ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) E.sumR := E.stepIdentityUnusedVariablesEq h0 ▸ E.onePointInfty h0.1
  have hI1 : BinaryForms.IsIntegerStepWithin (E.ringHomBound ((s : A.F), 1)) E.sumR := E.stepIdentityUnusedVariablesEq h1 ▸ E.onePointInfty h1.1
  have hEBound_2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.ringHomBound (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.ringHomBound (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.ringHomBound ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.ringHomBound ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, NumberFieldPrimesPlaceDegData.relToReal_2, e0, e1]
      rw [(A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.ringHomBound (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.ringHomBound (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, NumberFieldPrimesPlaceDegData.relToReal_2, e0]
      rw [(A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le (((A.B.grpOver ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have hinImpl : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1))).toReal := by
    intro j _
    have hstepImpl := primeCharP A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, NumberFieldPrimesPlaceDegData.relToReal_2]
    push_cast
    exact ENNReal.toReal_mono (topDistinct_3 E ℓ (j + 1)) hstepImpl
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1))).toReal :=
        Finset.sum_le_sum hinImpl
    _ = PadicValIntENNRealTheory.rangeToReal A E ℓ := rfl

theorem logBound_9 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ logInProof_6 2000 k R H := by
  have differentiableOnEqExp : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold logInProof_6
  push_cast at differentiableOnEqExp hsq ⊢
  nlinarith [mul_nonneg hsq differentiableOnEqExp]

end NeTopOfTsumNeTopCardIocTheory

open NeTopOfTsumNeTopCardIocTheory in
theorem toRealZero (hclosedInProof : PadicValIntENNRealTheory.PrimesLogCondition_4) (primeCharP : PadicValIntENNRealTheory.PrimesRelCondition) : PrimesStepCondition := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.subalgebraMvPolynomial (0, 1) := by
    have h := SubBigOperatorsTheory.SupportMonomialCondition_3.existsMvPolynomialAeval C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.subalgebraMvPolynomial ((s : A.F), 1) := SubBigOperatorsTheory.SupportMonomialCondition_3.existsMvPolynomialAeval C hsN
  have hSummableEqBy : C.ringHomBound 0 = C.E.ringHomBound (0, 1) := by simp [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound]
  have hCardLeR : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]
  set inrIdentitySubmodule : ℝ := ∑ v, A.D (z v) - A.D (C.ringHomBound 0) + logInProof_6 2000 k R H with hBelowMemRange
  set f : ℤ → ℝ := fun a => A.B.indepConditionNorm q (u ^ G) ((C.ringHomBound 0).step a) ((C.ringHomBound s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrIdentitySubmodule := by
    classical
    set S := (Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hclosedInProof A C.E h0 S
    rw [hCardLeR, C.diteEqLeftConstEq] at hT
    simp only [C.lab] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.relToReal_2 ℓ (u ^ G) ((C.E.ringHomBound (0, 1)).step a)
            ((C.E.ringHomBound ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, NumberFieldPrimesPlaceDegData.indepConditionNorm, Finset.mul_sum, SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * PadicValIntENNRealTheory.rangeToReal A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (stepBoundInProof_39 primeCharP C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, PadicValIntENNRealTheory.rangeToReal A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrIdentitySubmodule := by
          rw [hBelowMemRange, hSummableEqBy]
          linarith [logBound_9 k R H]
  have hNeInProof : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeInProof (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrIdentitySubmodule) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
