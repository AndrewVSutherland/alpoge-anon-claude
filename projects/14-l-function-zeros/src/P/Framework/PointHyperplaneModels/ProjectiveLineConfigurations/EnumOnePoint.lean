module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DataImage

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : submonoidEnd Λ M}
theorem matrixBound_57 (ξ η : submonoidEnd Λ M) : matrixInProof_16 (ξ ⊞₂ η) ≤ ξ.matrixInProof_16 + η.matrixInProof_16 := by
  rcases eq_or_ne ξ.matrixInProof_16 ⊤ with h | h; · simp [h]
  rcases eq_or_ne η.matrixInProof_16 ⊤ with h' | h'; · simp [h']
  obtain ⟨hf, hle⟩ := OfLeAddMulInfiniteTheory.addBound_18 ∅ (fun _ => (0 : M.F)) h h'
  rw [← ENNReal.toReal_le_toReal hf (ENNReal.add_ne_top.2 ⟨h, h'⟩), ENNReal.toReal_add h h']
  simp only [TotalDegreeTopCondition, ringHomEqSupport, Finset.sum_empty] at hle; linarith
theorem MatrixSubmonoidEndCondition.box (h : ξ.MatrixSubmonoidEndCondition) (h' : η.MatrixSubmonoidEndCondition) : MatrixSubmonoidEndCondition (ξ ⊞₂ η) :=
  (OfLeAddMulInfiniteTheory.addBound_18 ∅ (fun _ => (0 : M.F)) h h').1
theorem MatrixSubmonoidEndCondition.smul (h : ξ.MatrixSubmonoidEndCondition) (a : ℝ≥0) : MatrixSubmonoidEndCondition (a • ξ) := by
  unfold MatrixSubmonoidEndCondition at *; rw [matrixIdentity_64]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h
theorem addBound_18 (h : ξ.MatrixSubmonoidEndCondition) (h' : η.MatrixSubmonoidEndCondition) : TotalDegreeTopCondition N z ξ + TotalDegreeTopCondition N z η ≤ TotalDegreeTopCondition N z (ξ ⊞₂ η) :=
  (OfLeAddMulInfiniteTheory.addBound_18 N z h h').2
theorem mulIdentity_38 (a : ℝ≥0) (ξ : submonoidEnd Λ M) : TotalDegreeTopCondition N z (a • ξ) = a * TotalDegreeTopCondition N z ξ := by
  simp only [TotalDegreeTopCondition, ringHomEqSupport, mulIdentity_37, matrixIdentity_64, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub]
theorem matrixIdentity_49 (y : M.F) : TotalDegreeTopCondition N z (coeffEqSupport Λ y) = ∑ v ∈ N, conePairing (z v) y := by
  simp [TotalDegreeTopCondition, ringHomEqSupport, matrixIdentity_50, matrixEqZero_9]
theorem lowLimLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h : ξ.MatrixSubmonoidEndCondition) :
    (ξ.valueNonnegPolynomialLe d).MatrixSubmonoidEndCondition ∧ TotalDegreeTopCondition N z ξ ≤ TotalDegreeTopCondition N (fun v => d.mapFiltration (z v)) (ξ.valueNonnegPolynomialLe d) := OfLeAddMulInfiniteTheory.lowLimLe N z d h
structure DegMatrixCondition (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : submonoidEnd Λ M) : Prop where
  fin : h.MatrixSubmonoidEndCondition
  le : ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition → TotalDegreeTopCondition N z ξ ≤ conePairing ξ h
  eq : TotalDegreeTopCondition N z h = radius h ^ 2
variable {N z} {h h' : submonoidEnd Λ M}
theorem DegMatrixCondition.powLeDist (H : DegMatrixCondition N z h) (hξ : ξ.MatrixSubmonoidEndCondition) : 2 * TotalDegreeTopCondition N z ξ - radius ξ ^ 2 ≤ radius h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, RadialMetricAction.integrableOnEqIoi ξ h]
theorem DegMatrixCondition.sIdentity_3 (H : DegMatrixCondition N z h) (hξ : ξ.MatrixSubmonoidEndCondition) (h₁ : radius h ^ 2 ≤ 2 * TotalDegreeTopCondition N z ξ - radius ξ ^ 2) : ξ = h :=
  dist_le_zero.1 (by nlinarith [H.powLeDist hξ, dist_nonneg (x := ξ) (y := h)])
theorem DegMatrixCondition.submonoidEndLeMatrix_3 (H : DegMatrixCondition N z h) {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) :
    ∑ v ∈ N, submonoidEnd_2.isIntegralToSubring v (z v) x - x.ringHomEqSupport.toReal ≤ conePairing (L2Filtration.ofLatticeElement x) h := by
  have := H.le _ (OfLeAddMulInfiniteTheory.finToFinite hx).transNeENNReal
  rwa [OfLeAddMulInfiniteTheory.simpleEq N z hx] at this
private theorem subLeDist_34 (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : submonoidEnd Λ M) :
    (TotalDegreeTopCondition N z ξ - TotalDegreeTopCondition N z' ξ) - (TotalDegreeTopCondition N z η - TotalDegreeTopCondition N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => subLeDist_7 ξ η v (z v) (z' v)
  simp only [TotalDegreeTopCondition, Finset.sum_mul, Finset.sum_sub_distrib] at this ⊢; linarith
theorem DegMatrixCondition.filterLeDist {z' : OnePoint K → M.F} (H : DegMatrixCondition N z h) (H' : DegMatrixCondition N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have s1 := H.powLeDist H'.fin; rw [dist_comm h' h] at s1
  have : dist h h' ^ 2 ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [H'.powLeDist H.fin, subLeDist_34 N z z' h h', H.eq, H'.eq]
  nlinarith [dist_nonneg (x := h) (y := h'),
    Finset.sum_nonneg fun v (_ : v ∈ N) => dist_nonneg (x := z v) (y := z' v)]
theorem DegMatrixCondition.powLeDist_2 {z' : OnePoint K → M.F} (H : DegMatrixCondition N z h) (H' : DegMatrixCondition N z' h') :
    0 ≤ radius h' ^ 2 - radius h ^ 2 - 2 * (TotalDegreeTopCondition N z' h - TotalDegreeTopCondition N z h) ∧
      radius h' ^ 2 - radius h ^ 2 - 2 * (TotalDegreeTopCondition N z' h - TotalDegreeTopCondition N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  have s1 := H.powLeDist H'.fin; rw [dist_comm h' h] at s1
  have s2 := H'.powLeDist H.fin
  constructor
  · nlinarith [H.eq, sq_nonneg (dist h h')]
  · nlinarith [H.eq, H'.eq, subLeDist_34 N z z' h h', sq_nonneg ((∑ v ∈ N, dist (z v) (z' v)) - dist h h'),
      sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end submonoidEnd
theorem Data.eRealSubmonoidEnd {k : ℕ} (D : Data M k) (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : submonoidEnd.DegMatrixCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  have hE : OfLeAddMulInfiniteTheory.OnePointInjInjectiveData N nd := ⟨OfLeAddMulInfiniteTheory.injectiveInProof_27 D hg, hN⟩
  have le := fun (ξ : submonoidEnd Λ M) (hξ : ξ.MatrixSubmonoidEndCondition) => OfLeAddMulInfiniteTheory.matrixBound_85 D Λ hg hE hz hξ
  have fin := (D.saturatedFiltration.matrixENNRealLe (Λ := Λ) 0).1
  exact ⟨fin, le, le_antisymm ((le _ fin).trans_eq (RadialMetricAction.matrixEqPow _)) (OfLeAddMulInfiniteTheory.powBoundInProof_308 D Λ hg hE hz)⟩
end BinaryForms
end ArithmeticProofFramework
