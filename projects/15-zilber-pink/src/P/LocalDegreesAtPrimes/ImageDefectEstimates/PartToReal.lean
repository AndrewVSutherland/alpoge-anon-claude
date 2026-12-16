import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesLogCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace PrimesToRealCondition

theorem finInProof_5 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (e : ℕ) : A.B.toGaussianGeometry.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem matrixIdentity_525 (F : Type) [Field F] (e : ℕ) : intMatrixCast F (PadicValIntPureTheory.ev 0 e) = monomialRow ((0 : F), 1) e := by
  ext k i
  simp [monomialRow]

theorem matrixIdentity_388 (F : Type) [Field F] (e : ℕ) : intMatrixCast F (PadicValIntPureTheory.renameLeAdd e) = linearMulMatrix (1 : F) 0 e := by
  ext i j
  simp [linearMulMatrix]

theorem subIdentity_115 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (e : ℕ) :
    E.sections (e + 1) ⊓ (⊥ : A.M.Sub Unit).comap (intMatrixCast A.F (PadicValIntPureTheory.ev 0 (e + 1))) =
      (E.sections e).map (intMatrixCast A.F (PadicValIntPureTheory.renameLeAdd e)) := by
  have off : E.subalgebraMvPolynomial (0, -1) := ⟨by simp, fun v => by simpa [Data.natDegreeNeEval] using h₀.2 v⟩
  rw [matrixIdentity_525, matrixIdentity_388, submoduleSystemSub_2 (by simp), neg_zero, ← E.comapSubmoduleIdentity_5 off e, SubmoduleSystem.Sub.comapSubmoduleEqSub,
    inf_comm]

theorem addEqStepInProof_2 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (e : ℕ) :
    (E.sections (e + 1)).map (intMatrixCast A.F (PadicValIntPureTheory.ev 0 (e + 1))) = (E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e) := by
  have hidx : E.sectionCoeffCountAt ((E.sumR : ℝ) - e) = e + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.sumR : ℝ) - e⌉ = (E.sumR : ℤ) - e := by
      rw [show (E.sumR : ℝ) - e = (((E.sumR : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapDistinct h₀, hidx, matrixIdentity_525]

end PrimesToRealCondition

open PrimesToRealCondition in
theorem partToReal : ∀ (_ : SubDegCondition_4) (_ : SubDegCondition_5), PrimesToRealCondition := by
  intro hconstInProof_2 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.B.rankLeMinpoly (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (PadicValIntPureTheory.ev 0 (e + 1)) _ (finInProof_5 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := hconstInProof_2 A _ (finInProof_5 A E (e + 1))
  have h₂ := hMul A _ (finInProof_5 A E e)
  rw [subIdentity_115 A E h₀, addEqStepInProof_2 A E h₀] at h₁
  have h₄ : lamBinEntropy (e + 1 + 1) ≤ lamBinEntropy (2 * e + 2) := monotoneInProof_4 (by omega)
  have h₅ : lamBinEntropy (2 * e + 1) ≤ lamBinEntropy (2 * e + 2) := monotoneInProof_4 (by omega)
  unfold SubmoduleMaskElimMaskData.asIdealEqP
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
