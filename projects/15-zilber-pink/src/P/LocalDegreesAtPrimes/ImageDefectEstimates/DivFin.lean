import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesIsCoprimeCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace PrimesIsCoprimeCondition_3

theorem finInProof_5 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (e : ℕ) : A.B.toGaussianGeometry.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem matrixIdentity_797 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    intMatrixCast F (monomialRow p e) = monomialRow ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [monomialRow, intMatrixCast]

theorem matrixIdentity_831 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    intMatrixCast F (linearMulMatrix α β e) = linearMulMatrix (α : F) (β : F) e := by
  ext i j
  simp [linearMulMatrix, intMatrixCast]

theorem submoduleSystemIdentity_35 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : ℤ × ℤ} (hp : E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.sections (j + 1) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (monomialRow p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.sections j).map (intMatrixCast A.F (linearMulMatrix p.2 (-p.1) j)) := by
  have off : E.subalgebraMvPolynomial (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have hvImpl := hp.2 v
      simp only [Data.natDegreeNeEval] at h hvImpl
      exact hvImpl (by linear_combination -h)
  rw [matrixIdentity_797, submoduleSystemSub_2 hp.1, matrixIdentity_831, Int.cast_neg, ← E.comapSubmoduleIdentity_5 off j,
    SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_comm]

theorem addEqStepInProof (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : ℤ × ℤ} (hp : E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.sections (j + 1)).map (intMatrixCast A.F (monomialRow p (j + 1))) =
      (E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionCoeffCountAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapDistinct hp, hidx, matrixIdentity_797]

theorem logBound_338 (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toGaussianGeometry.IsStepGenerated S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.relGrpOver ℓ t S).toReal ≤ A.B.rankLeMinpoly t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end PrimesIsCoprimeCondition_3

open PrimesIsCoprimeCondition_3 in
theorem divFin : ∀ (_ : SubIsCoprimeCondition) (_ : PrimesPadicValIntCondition), PrimesIsCoprimeCondition_3 := by
  intro hDiv htraceInProof A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.sections j) hc (finInProof_5 A E j)
  have tau := logBound_338 A (monomialRow p (j + 1)) (finInProof_5 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (htraceInProof A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [addEqStepInProof A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ) *
      FiniteMassSubmoduleSystem.rank ((E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).firstMoment) * padicValInt ℓ (toAffinePoint_18 E v p) *
        FiniteMassSubmoduleSystem.rank ((E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold addLeCard SubmoduleMaskElimMaskData.asIdealEqP
  rw [submoduleSystemIdentity_35 A E hp, addEqStepInProof A E hp]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
