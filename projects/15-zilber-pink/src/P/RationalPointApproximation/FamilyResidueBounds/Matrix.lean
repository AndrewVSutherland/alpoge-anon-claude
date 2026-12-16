module
public import P.RationalPointApproximation.FamilyResidueBounds.DistLePow
public import P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (setoidKer)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.Ultralimits
open RadialMetricAction

theorem oneSmulEq_2 {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) {k : ℕ} (D : BinaryForms.Data M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = BinaryForms.toZeroMatrix (N v)) {s : K × K} (hs : s ≠ 0) :
    supportMonomialData_3 hM N D.z s = (D.h hM).fiber s :=
  supportMonomialDataEq hM D N (fun v => ⟨1, by rw [hg v, one_smul]⟩) hs

def matrixInProof_228 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem matrixIdentity_237 (K : Type) [Field K] (v : Fin 3) : BinaryForms.toZeroMatrix (onePoint_2 K v) = intMatrixCast K (matrixInProof_228 v) := by
  ext a b
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [matrixInProof_228, onePoint_2, BinaryForms.toZeroMatrix, intMatrixCast]
theorem matrixEqOne_34 (v : Fin 3) : (matrixInProof_228 v).det = 1 := by
  fin_cases v <;> simp [matrixInProof_228, Matrix.det_fin_two]
theorem matrixLeOne (v : Fin 3) : maxEntryNatAbs (matrixInProof_228 v) ≤ 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [matrixInProof_228]
theorem valueNeZero_108 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]

variable {A : ArithmeticGaussianGeometry} {Γ : Type} {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} {l : ℝ≥0} {ρ : ℕ}
theorem labIdentity_8 (P : Nat.Primes) (h : Loc Z) : A.reduceFiltration P (lab A.toGaussianGeometry l Z) = lab (A.res P) l Z := by
  rw [lab, lab, A.resIdentity, A.resIdentity_18 P (ResidueGeometry.setoidKer h)]
theorem resEqMatrix_2 (P : Nat.Primes) (y : A.M.F) : A.reduceFiltration P (matrixInProof_12 ρ y) = matrixInProof_12 ρ (A.reduceFiltration P y) := by
  rw [matrixInProof_12, matrixInProof_12, A.resIdentity_10, A.resIdentity_24]

private theorem inlBoundIdentity_3 {c : ℝ≥0} (hc : c ≠ 0) (y : A.M.F) :
    (c • y).discretize 1 0 one_pos = c • y.discretize (1 / c) 0 (by positivity) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine L2Filtration.ext (funext fun a => ?_)
  have e : a / c / (1 / c) = a := by field_simp
  rw [L2Filtration.inlBoundEqStep, L2Filtration.stepBoundInProof hc, L2Filtration.stepBoundInProof hc, L2Filtration.inlBoundEqStep]
  simp only [zero_add, sub_zero, div_one, one_mul, e]
  ring_nf

private theorem mulIdentity_191 {c : ℝ≥0} (hc : c ≠ 0) (B : ℝ≥0) (y : A.M.F) : (c • y).truncate (c * B) = c • y.truncate B := by
  have hc' : (0 : ℝ) < c := by positivity
  refine L2Filtration.ext (funext fun a => ?_)
  rw [L2Filtration.stepIdentity, L2Filtration.stepBoundInProof hc, L2Filtration.stepBoundInProof hc, L2Filtration.stepIdentity, NNReal.coe_mul]
  simp only [div_le_iff₀ hc', neg_mul, mul_comm (B : ℝ)]

theorem labBound {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) (hl : l ≠ 0) (h : DependsOn Z (I : Set MixedAlphabetIndex)) :
    A.IsFiniteStepGenerated (matrixInProof_12 ρ (lab A.toGaussianGeometry l Z)) ∧
    d.D (matrixInProof_12 ρ (lab A.toGaussianGeometry l Z)) ≤ C * (RadialMetricAction.radius (lab A.toGaussianGeometry l Z) + 1) ∧
    ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) Unit ((matrixInProof_12 ρ (lab A.toGaussianGeometry l Z)).step a) := by
  have on : (PartitionPath.F (Setoid.ker Z)).IsFiltrationOn I := PartitionPath.zeroLeOneMove (ResidueGeometry.dependsOnIffElimInr.1 h)
  have hl' : (0 : ℝ) < 1 / (l : ℝ) := by positivity
  obtain ⟨fin, hD⟩ := hA.filterLocal _ (1 / l) 0 hl' (ρ / l) ⟨I, on⟩
  have e : matrixInProof_12 ρ (lab A.toGaussianGeometry l Z) =
      l • ((A.F (PartitionPath.F (Setoid.ker Z))).discretize (1 / l) 0 hl').truncate (ρ / l) := by
    rw [matrixInProof_12, lab, inlBoundIdentity_3 hl, ← mulIdentity_191 hl, mul_div_cancel₀ _ hl]
  rw [e]
  refine ⟨fin.smul l, ?_, fun a => ?_⟩
  · have sc := d.natAbsEqMul_2 l 0 (((A.F (PartitionPath.F (Setoid.ker Z))).discretize (1 / l) 0 hl').truncate (ρ / l))
    rw [L2Filtration.natAbsEqX] at sc
    rw [sc, lab, RadialMetricAction.valuationIdentity_3]
    have hAlgebraMapNeZero : (0 : ℝ) < l := by positivity
    calc (l : ℝ) * d.D _ ≤ l * (C * (RadialMetricAction.radius (A.F (PartitionPath.F (Setoid.ker Z))) + 1 / l)) :=
          mul_le_mul_of_nonneg_left hD hAlgebraMapNeZero.le
      _ = C * (l * RadialMetricAction.radius (A.F (PartitionPath.F (Setoid.ker Z))) + 1) := by field_simp
  · rw [L2Filtration.stepBoundInProof hl, L2Filtration.stepIdentity]
    split_ifs
    · exact .top _
    · exact .gen ⟨_, _, ⟨I, on⟩, on, rfl⟩
    · exact .bot _

theorem lab_5 {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) (h : Loc Z) : A.IsFiniteStepGenerated (matrixInProof_12 ρ (lab A.toGaussianGeometry l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [lab, RadialMetricAction.zero_smul']
    exact (ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff.inlBound 0 one_pos).inlConditionLeDist ρ
  · obtain ⟨I, hI⟩ := h
    exact (labBound hA hl hI).1

theorem massBound {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.IsFiniteStepGenerated (y v))
    (hρ : ∀ v, BinaryForms.IsIntegerStepWithin (y v) ρ) (P : Nat.Primes) : RadialMetricAction.radius (supportMonomialData_3 A.mass (onePoint_2 ℚ) y (0, 1)) ≤
      RadialMetricAction.radius (evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P (onePoint_2 _) (fun v => A.reduceFiltration P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, hz, hR⟩ := equivFinIdentity injectiveOnePoint hρ
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A 3 :=
    { D with existsIsUnitFactorial := matrixInProof_228, cast v := (hg v).trans (matrixIdentity_237 ℚ v), one := matrixEqOne_34, fin v := hz ▸ hf v, H := 1,
             bound := matrixLeOne }
  obtain ⟨D', hg', hz', hR'⟩ := equivFinIdentity (K := AlgebraicClosure (ZMod P)) injectiveOnePoint
    fun v => A.supportMonomialRes P (hρ v)
  have red : E.ResCondition P D' :=
    ⟨fun v => (hg' v).trans (matrixIdentity_237 _ v),
      fun v => by rw [hz']; exact congrArg _ (congrFun hz v).symm, hR'.trans hR.symm⟩
  obtain ⟨evalInProof_2, hexc, -, law⟩ := hA.goodReduction E
  have e := (law P D' red).1 (0, 1) (BinaryForms.homogeneousCoords ((0 : AlgebraicClosure (ZMod P)) : OnePoint _))
    (valueNeZero_108 ℚ) (BinaryForms.valueNeZero_4 _)
  rw [evalIdentityEqSupportMonomial (A.res P).mass P injectiveOnePoint (fun v => ⟨ρ, A.supportMonomialRes P (hρ v)⟩), ← hz',
    oneSmulEq_2 _ D' hg' (BinaryForms.valueNeZero_4 _), ← hz, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)]
  exact (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) two_ne_zero).1
    (by rw [e]; linarith [hexc P])

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits
