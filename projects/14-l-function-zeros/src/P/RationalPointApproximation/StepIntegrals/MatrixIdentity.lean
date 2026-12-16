module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem matrixIdentity_740 {p : ℚ × ℚ} (hp : p ≠ 0) :
    F.endInProof = (1 - 1 / (k : ℝ)) * ∑ v, conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) -
      (1 - 1 / (2 * k : ℝ)) * radius ((F.E.saturatedFiltration.fiber p).shift F.E.sumR) ^ 2 + 1 / 2 * ∑ v, radius (F.logDetEqMax v) ^ 2 := by
  have hk : (k : ℝ) ≠ 0 := by
    have := F.two_le
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have hCardLeR : (F.E.sumR : ℝ) = k * F.intermediateFieldFrame := by
    have h : F.E.sumR = ∑ v, F.E.R v := rfl
    rw [h]
    simp [F.arrIdentityIdentity]
  have algebraMapInProof_147 : ∀ v, (F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).firstMoment = ∑ v, (F.E.z v).firstMoment :=
    fun v => F.E.sumIdentity_3 (by simp)
  have hmp : (F.E.saturatedFiltration.fiber p).firstMoment = ∑ v, (F.E.z v).firstMoment := F.E.sumIdentity_3 hp
  have sqrtLog_7 : ∀ (x : A.M.F) (c : ℝ),
      radius (x.shift c) ^ 2 = radius x ^ 2 + 2 * c * x.firstMoment + c ^ 2 * ArithmeticProofFramework.totalRank (A.M.Sub Unit) := by
    intro x c
    rw [← matrixEqPow, L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentity_26, L2Filtration.natAbsEqAdd, matrixEqPow]
    ring
  have hPowIdentityIdentity_2 : F.E.saturatedFiltration.limUnderCofinite F.E.saturatedFiltration = radius (F.E.saturatedFiltration.fiber p) ^ 2 := BinaryForms.SaturatedFiltration.powIdentity_8 _ hp
  have h1 : ∑ v, conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) =
      ∑ v, conePairing (F.E.z v) (F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)) + (F.E.sumR : ℝ) * ∑ v, (F.E.z v).firstMoment +
        k * (F.intermediateFieldFrame * (∑ v, (F.E.z v).firstMoment + F.E.sumR * ArithmeticProofFramework.totalRank (A.M.Sub Unit))) := by
    simp only [logDetEqMax, L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentity_26, L2Filtration.natAbsEqAdd, algebraMapInProof_147,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ v, radius (F.logDetEqMax v) ^ 2 = ∑ v, radius (F.E.z v) ^ 2 + 2 * F.intermediateFieldFrame * ∑ v, (F.E.z v).firstMoment +
      k * ((F.intermediateFieldFrame : ℝ) ^ 2 * ArithmeticProofFramework.totalRank (A.M.Sub Unit)) := by
    simp only [logDetEqMax, sqrtLog_7, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := sqrtLog_7 (F.E.saturatedFiltration.fiber p) F.E.sumR
  rw [hmp] at h3
  rw [h1, h2, h3, endInProof, hPowIdentityIdentity_2, hCardLeR]
  field_simp
  ring

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
