import P.LocalDegreesAtPrimes.ImageDefectEstimates.ENNRealBigOperators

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
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem addEqStepInProof (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : ℤ × ℤ} (hp : E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)))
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
      FiniteMassSubmoduleSystem.rank ((E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) * (j * ht p) + 2 * lamBinEntropy (j + 1 + 1) := by
    unfold addLeCard
    rw [ht, addEqStepInProof A E hp j]
    exact K
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
