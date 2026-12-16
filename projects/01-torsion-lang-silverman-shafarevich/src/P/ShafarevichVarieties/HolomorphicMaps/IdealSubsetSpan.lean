import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.HolomorphicMaps.MapSourceEventuallyNhds
import P.ShafarevichVarieties.ProjectiveImmersions.Isomorphic
set_option autoImplicit false

open MvPolynomial Filter Topology SmoothHypersurfaces
open Matrix hiding vec

namespace ProjectiveVarieties.Hodge
namespace sourceInProof_3
variable {N : ℕ} {J : Type} {G : J → addSubmonoidInProof N} {x : E N}

theorem totalDegreeEqTrace (x z : E N) : trace (continuousLinearMapProj x * continuousLinearMapProj z) = matrixInProof z x * matrixInProof x z / (matrixInProof x x * matrixInProof z z) := by
  show ∑ i, ∑ j, x i * star (x j) / matrixInProof x x * (z j * star (z i) / matrixInProof z z) =
    (∑ i, star (z i) * x i) * (∑ j, star (x j) * z j) / _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem isUnitGtElim (h : ∀ j, eval x (G j) = 0) {w : E N} (hw : instLogDetMax G x w = 0) {f : addSubmonoidInProof N} (hf : f ∈ gen G) :
    eval x f = 0 ∧ ∑ i, eval x (pderiv i f) * w i = 0 := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨j, rfl⟩ := m
    exact ⟨h j, congrFun hw j⟩
  | zero => simp
  | add f g _ _ a b =>
    refine ⟨by rw [map_add, a.1, b.1, add_zero], ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib, a.2, b.2, add_zero]
  | smul g f _ a =>
    refine ⟨by rw [smul_eq_mul, map_mul, a.1, mul_zero], ?_⟩
    simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum,
      a.2, mul_zero]

theorem evalIdentity_29 {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (h : ∀ j, eval x (G j) = 0) : instLogDetMax G x x = 0 := by
  refine _root_.funext fun j => ?_
  have := congrArg (eval x) (hG j).sum_X_mul_pderiv
  rw [map_nsmul, h j, smul_zero, map_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [map_mul, eval_X, mul_comm]

end sourceInProof_3

theorem idealSubsetSpan_2 : ConeIsCompactCondition := fun N J G x => by
  refine ⟨⟨fun h => ⟨h.1, fun j => h.2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩,
    fun h w => ⟨fun hw => _root_.funext fun j => hw _ (Ideal.subset_span ⟨j, rfl⟩), fun hw f hf => (sourceInProof_3.isUnitGtElim h.2 hw hf).2⟩,
    fun a ha => ?_, fun h => ⟨IsCompactRangeMemNhdsProdIffTheory.continuousAtInProof_4 h, injectiveNeSubmatrix.matrixNeZero_38 h, fun z hz => ⟨fun e => IsCompactRangeMemNhdsProdIffTheory.aevalNeIdeal hz e.symm, ?_⟩⟩,
    fun d hG h => ⟨sourceInProof_3.evalIdentity_29 hG h.2, fun a ha => ⟨⟨smul_ne_zero ha h.1, fun j => ?_⟩, fun w => ?_⟩⟩⟩
  · exact (sourceInProof_3.isUnitGtElim (w := 0) h.2 (_root_.funext fun j => by simp [instLogDetMax]) hf).1
  · by_cases h : x = 0
    · rw [h, smul_zero]
    · exact IsCompactRangeMemNhdsProdIffTheory.matrixStarEq h ha
  · have e : matrixInProof z x = star (matrixInProof x z) := by simp [matrixInProof, dotProduct, mul_comm]
    rw [sourceInProof_3.totalDegreeEqTrace, e]
    simp [injectiveNeSubmatrix.matrixNeZero_38 h, injectiveNeSubmatrix.matrixNeZero_38 hz]
  · rw [injectiveNeSubmatrix.evalIff (hG j), h.2 j, mul_zero]
  · rw [injectiveNeSubmatrix.subIdentity_93 hG, smul_eq_zero_iff_right (pow_ne_zero _ ha)]

end ProjectiveVarieties.Hodge
