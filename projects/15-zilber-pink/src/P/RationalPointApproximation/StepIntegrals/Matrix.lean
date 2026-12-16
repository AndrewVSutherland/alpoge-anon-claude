module

public import P.RationalPointApproximation.StepIntegrals.BoxExport
public import P.ResidueGeometry.UnipotentAveraging.ExpectLeExpectMulExpect

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (stepIdentity_32 NumberFieldAlgebraMapCondition StepStepConditionCondition dataInProof_2 injectiveData subInProof_72)
export _root_.ArithmeticProofFramework.ResidueGeometry (onePointIdentity_5 lowDigits resIdentity_7)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ExpectSumCommExpectConstTheory

section Field
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k m : ℕ}

def matrixInProof_354 (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem supportMonomialEqMatrix_4 (i : Fin (m + 1)) :
    BinaryForms.toZeroMatrix (boxSubmoduleZMod_2 K i : OnePoint K) = intMatrixCast K (matrixInProof_354 i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [onePointIdentity_5, boxSubmoduleZMod_2, matrixInProof_354]

theorem univSupLeAdd (i : Fin (m + 1)) : maxEntryNatAbs (matrixInProof_354 i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.isLt
  fin_cases a <;> fin_cases b <;> simp [matrixInProof_354]; omega

theorem dataInProof_6 {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (dataInProof_2 c h U).subalgebraMvPolynomial (x, 1) :=
  ⟨fun e => one_ne_zero (congrArg Prod.snd e), fun v e => hx v <| by
    simpa [BinaryForms.Data.natDegreeNeEval, dataInProof_2, onePointIdentity_5, ← sub_eq_add_neg, sub_eq_zero] using e⟩

theorem injectiveDataEqData [Infinite K] (hM : M.mass = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ}
    {z : ι → M.F} {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K}
    (hx : ∀ v, x ≠ ν (σ v)) :
    injectiveData hM ν ϑ r z σ x = (ϑ • (dataInProof_2 _ h (lab ϑ r z σ)).ringHomBound (x, 1)).shift (-(r * ϑ)) := by
  rw [injectiveDataEqLab hM h]
  congr 2
  exact BinaryForms.Data.stepIdentityUnusedVariablesEq _ (dataInProof_6 h _ hx)

theorem stepIdentity_22 {W : GaussianGeometry K} (g : mixedRenamingGroup) (z : W.M.F) (a : ℝ) :
    L2Filtration.ofLatticeElement ((g • z).step a) = g • (L2Filtration.ofLatticeElement (z.step a) : W.M.F) :=
  L2Filtration.ext <| funext fun b => by
    simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct, L2Filtration.stepEqBot_2]
    split_ifs <;> simp

end Field

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {k m : ℕ}

theorem dataIdentity {σ : Fin k → Fin (m + 1)} (h : Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ))
    {U : Fin k → A.M.Sub Unit} (hU : ∀ v, A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement (U v))) :
    ∃ E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k, E.toData = dataInProof_2 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.existsIsUnitFactorial v = matrixInProof_354 (σ v) :=
  ⟨⟨dataInProof_2 _ h U, fun v => matrixInProof_354 (σ v), fun v => supportMonomialEqMatrix_4 (σ v),
    fun _ => by simp [matrixInProof_354], hU, m + 1, fun v => univSupLeAdd (σ v)⟩,
    rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → mixedRenamingGroup) {σ : Fin (2 * r) → Fin (m + 1)}

theorem labIdentity_3 (hA : NumberFieldAlgebraMapCondition d C) (hValuePos_4 : 0 < ϑ) (fin : A.IsFiniteStepGenerated z₀)
    (cellInProof : StepStepConditionCondition z₀ ϑ (r * ϑ)) :
    (∀ v, A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement (lab ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (L2Filtration.ofLatticeElement (lab ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨hfin, hsum⟩ := stepIdentity_32 hA fin (NNReal.coe_pos.2 hValuePos_4) cellInProof
  refine ⟨fun v => ?_, hsum ▸ congrArg _ (Finset.sum_congr rfl fun v _ => ?_)⟩ <;> erw [stepIdentity_22]
  exacts [(hfin _).valuationStrictBound _, d.actNatAbsEq _ (hfin _)]

theorem injectiveDataLeLog (hA : NumberFieldAlgebraMapCondition d C) (hValuePos_4 : 0 < ϑ) (fin : A.IsFiniteStepGenerated z₀)
    (cellInProof : StepStepConditionCondition z₀ ϑ (r * ϑ)) (h : Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ)) :
    A.IsFiniteStepGenerated (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  have hlab := labIdentity_3 (σ := σ) g hA hValuePos_4 fin cellInProof
  obtain ⟨E, hE, hH, -⟩ := dataIdentity h hlab.1
  have h0 : ∀ v, (0 : ℚ) ≠ boxSubmoduleZMod_2 ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have hSLeUniv : injectiveData A.mass (boxSubmoduleZMod_2 ℚ) ϑ r (fun i => g i • z₀) σ 0 =
      (ϑ • E.ringHomBound (atTopElim (0, 1))).shift (-(r * ϑ)) := by simp [injectiveDataEqData A.mass h h0, hE, atTopElim]
  have DifferentiableCondition := hA.clsInProof E (0, 1) (isCoprime_zero_left.2 isUnit_one)
    (by simpa [atTopElim, hE] using dataInProof_6 h _ h0)
  simp [BinaryForms.Data.sumR, hE, dataInProof_2, hH, ht] at DifferentiableCondition
  refine ⟨hSLeUniv ▸ ((ArithmeticGaussianGeometry.imageSubset _ E.fin _).smul _).natAbsInProof _, ?_⟩
  rw [hSLeUniv, d.natAbsEqMul_2, ← hlab.2, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa [hE, dataInProof_2] using DifferentiableCondition) ϑ.2

theorem distLeMul_18 (P : Nat.Primes) (h : Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ))
    (h' : Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod P) ∘ σ)) {E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A (2 * r)}
    (hE : E.toData = dataInProof_2 _ h (lab ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.existsIsUnitFactorial v = matrixInProof_354 (σ v))
    {δ : ℝ} (hδ : ∀ E' : BinaryForms.Data (A.res P).M (2 * r), E.ResCondition P E' → ∀ x : ℤ × ℤ,
      E'.subalgebraMvPolynomial (x.1, x.2) → dist (A.reduceFiltration P (E.ringHomBound (atTopElim x))) (E'.ringHomBound (x.1, x.2)) ≤ δ) (x : ℕ)
    (hx : ∀ v, (x : AlgebraicClosureZMod P) ≠ boxSubmoduleZMod_2 _ (σ v)) :
    dist (A.reduceFiltration P (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) ϑ r (fun i => g i • z₀) σ x))
      (injectiveData (A.res P).mass (boxSubmoduleZMod_2 _) ϑ r (fun i => g i • A.reduceFiltration P z₀) σ x) ≤ ϑ * δ := by
  have red : E.ResCondition P (dataInProof_2 _ h' (lab ϑ r (fun i => g i • A.reduceFiltration P z₀) σ)) :=
    ⟨fun v => hg v ▸ supportMonomialEqMatrix_4 (σ v), fun v => by
      show L2Filtration.ofLatticeElement (subInProof_72 ϑ r (g (σ v) • A.reduceFiltration P z₀) v) = A.reduceFiltration P (E.toData.z v)
      rw [hE, ← resIdentity_7]; exact (ArithmeticGaussianGeometry.resEqRed_2 P _).symm, (congrArg BinaryForms.Data.R hE).symm⟩
  have hxQ : ∀ v, (x : ℚ) ≠ boxSubmoduleZMod_2 ℚ (σ v) := fun v e => hx v (by rw [Nat.cast_inj.1 e]; rfl)
  have key := hδ _ red (x, 1) (by simpa using dataInProof_6 h' _ hx)
  simp only [hE, atTopElim, Int.cast_natCast, Int.cast_one] at key
  rw [injectiveDataEqData A.mass h hxQ, injectiveDataEqData (A.res P).mass h' hx, ArithmeticGaussianGeometry.resIdentity_9,
    ArithmeticGaussianGeometry.resIdentity, L2Filtration.distIdentity_17, RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left key ϑ.2

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
