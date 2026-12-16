module
public import P.PrimeDigitModels.FibRadiusFormulas.MatrixEqZero
public import P.PrimeDigitModels.FibRadiusFormulas.ExpandLtMemNhds
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M)

theorem setoidIdentity_11 {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ElimInrCondition_2 B γ (y v)) (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => (ω v • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v ⊞₂ β v • OnePointMeasurableRealToNNRealTheory.V B γ) ⊞₂ y v) s =
      (onePointZMod_7 N ω • setoidInProof B γ (onePointZMod_14 N ω s) ⊞₂ fibZMod p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • OnePointMeasurableRealToNNRealTheory.V B γ := by
  have hV : L2Filtration.IsOpposite (V B γ) (V' B γ) := zeroNeOneSub B hγ
  have hValueNeZero_21 : ∀ (a : ℝ≥0) u, RadialMetricAction.IdealIndRenameBindData (V B γ) (V' B γ) (a • setoidInProof B γ u) := fun a u =>
    monoFderiv (setoidInProof_7 B hγ hγ u).1 a
  have hA : ∀ v ∈ N, (ω v • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v ⊞₂ β v • OnePointMeasurableRealToNNRealTheory.V B γ) ⊞₂ y v =
      (ω v • setoidInProof B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • OnePointMeasurableRealToNNRealTheory.V B γ := by
    intro v hvImpl
    rw [← (setoidIdentity_2 B hγ v).1, boxIdentity, smul_smul, ZeroSmulMetricSpaceTheory.addIdentity_100]
    exact elimHyEq hV (hValueNeZero_21 _ v) (ElimInrCondition_2.setoidInProof_7 hγ (hy v hvImpl)) _
  rw [memMapInvFunEq N s hA,
    sumIdentity_83 hV (fun v hvImpl => unfoldMatrixBound hV (hValueNeZero_21 _ v) (ElimInrCondition_2.setoidInProof_7 hγ (hy v hvImpl)))]
  congr 1
  unfold fibZMod
  have h := hLMonoFibreGt p (matrixIdentity_7 B) (setoidGt (B := B) hγ hI) N
    (fun u => y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) u)) (fun v hvImpl => by simpa using ElimInrCondition_2.setoidGt_2 hγ (hy v hvImpl)) ω
    (fun u => ω (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) u)) (fun v _ => by simp) s
  simpa using h

end ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
