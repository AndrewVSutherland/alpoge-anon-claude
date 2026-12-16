import P.LocalDegreesAtPrimes.ImageDefectBasics.PrimesRelCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.FinCoeInjective
import P.LocalDegreesAtPrimes.ImageDefectBasics.PrimesIsCoprimeCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.SubDegCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.SubIdentity
import P.LocalDegreesAtPrimes.ImageDefectBasics.MatrixSubCondition
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

section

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

theorem stepBoundInProof_39 (primeCharP : PadicValIntENNRealTheory.PrimesRelCondition) (E : A.B.SupportMonomialDataMatrixDegData k) {s u : A.idealMvPowerSeries} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.subalgebraMvPolynomial (0, 1)) (h1 : E.subalgebraMvPolynomial ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.relToReal_2 ℓ (u ^ G) ((E.ringHomBound (0, 1)).step a)
        ((E.ringHomBound ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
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
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (j + 1))
        (E.sections (j + 1))).toReal :=
        Finset.sum_le_sum hinImpl
    _ = PadicValIntENNRealTheory.rangeToReal A E ℓ := rfl

theorem logBound_9 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        logInProof_6 2000 k R H := by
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
  set f : ℤ → ℝ := fun a => A.B.indepConditionNorm q (u ^ G) ((C.ringHomBound 0).step a)
      ((C.ringHomBound s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrIdentitySubmodule := by
    classical
    set S := (Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hclosedInProof A C.E h0 S
    rw [hCardLeR, C.diteEqLeftConstEq] at hT
    simp only [C.lab] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.relToReal_2 ℓ (u ^ G) ((C.E.ringHomBound (0, 1)).step a)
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

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace CardUnitLogOneTheory

theorem natAbsLeOne (e : ℕ) (k : Unit) (i : Fin e) : (PadicValIntPureTheory.ev 0 e k i).natAbs ≤ 1 := by
  rw [PadicValIntPureTheory.depIdentity_2]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end CardUnitLogOneTheory

theorem arithmeticAllDegreesForm_41 : ∀ (_ : Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.MatrixSubCondition), SubDegCondition_4 := by
  intro comonInProof A e S hS
  have h := comonInProof A (PadicValIntPureTheory.ev 0 e) S 1 hS one_ne_zero (CardUnitLogOneTheory.natAbsLeOne e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace NotIsCoprimeZeroZeroCeilIntCastTheory

theorem finInProof_5 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (e : ℕ) : A.B.toGaussianGeometry.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem oneLeMax_2 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem matrixLeMax (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (monomialRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [monomialRow, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem addEqStepInProof (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : ℤ × ℤ}
    (hp : E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.sections (j + 1)).map (intMatrixCast A.F (monomialRow p (j + 1))) =
      (E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionCoeffCountAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapDistinct hp, hidx]
  exact congrArg (fun t => (E.sections (j + 1)).map t) (matrixIdentity_69 (Int.castRingHom A.F) p (j + 1))

end NotIsCoprimeZeroZeroCeilIntCastTheory

open NotIsCoprimeZeroZeroCeilIntCastTheory in
theorem arithmeticAllDegreesForm_35 : ∀ (_ : Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.MatrixSubCondition), IsCoprimeSupportMonomialCondition := by
  intro comonInProof A k E p j hcop hp hj
  have pos := oneLeMax_2 hcop
  have K := comonInProof A (monomialRow p (j + 1)) (E.sections (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (finInProof_5 A E (j + 1)) (pow_ne_zero j (by omega)) (matrixLeMax p j)
  rw [addEqStepInProof A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : lamBinEntropy (j + 1 + 1) ≤ lamBinEntropy (4 * E.sumR + 1) := monotoneInProof_4 (by omega)
  have h₀ := valueNonneg_22 (4 * E.sumR + 1)
  have hK : addLeCard A (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      FiniteMassSubmoduleSystem.rank ((E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) * (j * ht p) + 2 * lamBinEntropy
          (j + 1 + 1) := by
    unfold addLeCard
    rw [ht, addEqStepInProof A E hp j]
    exact K
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace TopAddHasSumLeTheory
open Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

theorem natAbsLePow_2 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem natAbsLePow_7 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (BinaryForms.matrixInProof_290 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinaryForms.matrixInProof_290
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbsLePow_2 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem natAbsLePow_6 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (BinaryForms.matrixInProof_296 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinaryForms.matrixInProof_296
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbsLePow_2 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : SubmoduleMaskElimMaskData) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (s * t) =
    intMatrixCast A.F s * intMatrixCast A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem matrixIdentity_165 [DecidableEq ι] (q : ℤ) : intMatrixCast A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sIdentity_26 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (intMatrixCast A.F l)).map (intMatrixCast A.F t) = S := by
  rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_45, h, matrixIdentity_165,
    SubmoduleSystem.Sub.smulMemMapSmulEq (Int.cast_ne_zero.2 hq).isUnit, SubmoduleSystem.Sub.matrixEqS]

theorem submoduleSystemEqBot [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F l) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapEqV, ← mulIdentity_45, h, matrixIdentity_165,
    SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (Int.cast_ne_zero.2 hq).isUnit, SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq,
        SubmoduleSystem.Sub.subEqBot_2]

theorem submoduleSystemBound_13 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F l) ≤ SubmoduleSystem.Sub.comap (intMatrixCast A.F t - intMatrixCast A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIff_3, SubmoduleSystem.Sub.comapEqV, ← PrimesMatrixCondition_7.subIdentity_48, ← mulIdentity_45,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show intMatrixCast A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    SubmoduleSystem.Sub.comapSubmoduleEqTop]
  exact le_top

theorem padicValIntLeToReal [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toGaussianGeometry.IsStepGenerated (S.map (intMatrixCast A.F l))) :
    padicValInt ℓ q * FiniteMassSubmoduleSystem.rank S ≤ (A.B.relGrpOver ℓ t (S.map (intMatrixCast A.F l))).toReal := by
  have hNeInProof : A.B.relGrpOver ℓ t (S.map (intMatrixCast A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hslImpl : (S.map (intMatrixCast A.F l)).map (intMatrixCast A.F s) = S := by
    simpa using sIdentity_26 A one_ne_zero (by rw [hs, one_smul]) S
  have e := grpOver_4 subIdentity_23 A ℓ t (q • s) (S.map (intMatrixCast A.F l)) (submoduleSystemBound_13 A h hs S)
  rw [e, matrixGrpOver subIdentity_23 A ℓ q s _ hq, hslImpl] at hNeInProof ⊢
  rw [ENNReal.toReal_add (fun h' => hNeInProof (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem logBound_265 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toGaussianGeometry.IsStepGenerated (S.map (intMatrixCast A.F l))) :
    FiniteMassSubmoduleSystem.rank S * Real.log |(q : ℝ)| ≤ A.B.rankLeMinpoly t (S.map (intMatrixCast A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.relGrpOver ℓ t (S.map (intMatrixCast A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasSum_log_mul_padicValInt q).mul_left (FiniteMassSubmoduleSystem.rank S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padicValIntLeToReal A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem mulBoundInProof_180 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem degBoundInProof_7 (comonInProof : Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.MatrixSubCondition) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toGaussianGeometry.IsStepGenerated S) :
    A.dg.deg (S.map (intMatrixCast A.F l)) ≤ A.dg.deg S - FiniteMassSubmoduleSystem.rank S * Real.log (c.natAbs : ℝ) + 2 * lamBinEntropy
        (2 * e + 1) := by
  have hX : A.B.toGaussianGeometry.IsStepGenerated (S.map (intMatrixCast A.F l)) := SubmoduleSystem.GeneratedBy.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := comonInProof A t (S.map (intMatrixCast A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [submoduleSystemEqBot A hq h, sIdentity_26 A hq h, (degIdentityEquivFin A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := logBound_265 A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := mulBoundInProof_180 e (L := FiniteMassSubmoduleSystem.rank S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [SubmoduleSystem.Sub.sIdentity_2 S ⊥, FiniteMassSubmoduleSystem.rank_bot]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end TopAddHasSumLeTheory

open TopAddHasSumLeTheory in
theorem arithmeticAllDegreesForm_42 : ∀ (_ : Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.MatrixSubCondition), SubIsCoprimeCondition := by
  intro comonInProof A p e S hcop hS
  obtain ⟨s, hs⟩ := BinaryForms.matrixEqOne_15 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundInProof_7 A comonInProof hc hs (BinaryForms.matrixEqPow_6 _ _ e)
      (natAbsLePow_7 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundInProof_7 A comonInProof hc hs (BinaryForms.matrixEqPow_3 _ _ e)
      (natAbsLePow_6 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end
