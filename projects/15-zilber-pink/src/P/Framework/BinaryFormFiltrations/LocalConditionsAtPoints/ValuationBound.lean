module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.LinearMapMulLeft
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.DistBound
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.PowIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem geOfTendstoEventuallyGtAtTopLe (D : Data M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : SaturatedFiltration M) :
    D.saturatedFiltration.limUnderCofinite c / ξ ≤ c.isIntegralToSubring g (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) :=
  submoduleInProof_28.geOfTendstoEventuallyGtAtTopLe (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) c
theorem addBound_2 (hM : M.mass = 1) (D : Data M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.subalgebraMvPolynomial (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : IsIntegerStepWithin z' R') : let x := (D.ringHomBound (-g 0 1, g 0 0)).shiftByNegFirstMoment
    radius x ^ 2 / ξ - dist z'.shiftByNegFirstMoment (ξ⁻¹ • x) * radius x ≤
      (D.h hM).matrixLimUnder g z' R' - z'.firstMoment * ∑ v, (D.z v).firstMoment := by
  intro x
  have hSLeUniv : D.saturatedFiltration.fiber (onePointMatrix g) = D.ringHomBound (-g 0 1, g 0 0) := D.stepIdentityUnusedVariablesEq hoff
  have spanUniv_33 : (D.saturatedFiltration.fiber (onePointMatrix g)).firstMoment = ∑ v, (D.z v).firstMoment := D.sumIdentity_3 hoff.1
  have key := submoduleInProof_28.distBound_149 (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) hM z'
  rw [SaturatedFiltration.natAbsInlBoundEq hg _ hz, spanUniv_33, hSLeUniv] at key
  change _ ≤ D.saturatedFiltration.matrixLimUnder g z' R' - _
  linarith
theorem submodulePowIdentityGe (Λ : Frobenius K) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (Λ.q : ℝ≥0) • D.saturatedFiltration.fiber (Λ.φ p.1, Λ.φ p.2) := by
  simpa only [Λ.apply_eq_pow] using
    submoduleInProof_28.powIdentity_140 (submoduleInProof_28.expandCondition_2 Λ) D D' (fun v a => (hg v a).trans (Λ.apply_eq_pow _)) hz hp
theorem valuationBound_3 (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.saturatedFiltration.fiber p = ((P : ℝ≥0) ^ i) • D.saturatedFiltration.fiber (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  rw [submoduleInProof_28.powIdentity_140 (submoduleInProof_28.expandCondition (K := K) P i) D D' hg
    (fun v => by rw [hz v]; push_cast; rfl) hp]
  push_cast
  rfl
end BinaryForms
end ArithmeticProofFramework
