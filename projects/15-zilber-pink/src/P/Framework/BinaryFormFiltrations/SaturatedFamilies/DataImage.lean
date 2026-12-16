module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SimpleLim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace OfLeAddMulInfiniteTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : Data M k) (Λ : Frobenius K)
variable {nd : Fin k → OnePoint K}

theorem phaseEqMul {v : Fin k} {s : OnePoint K} (h : D.natDegreeNeEval v (homogeneousCoords s) = 0) : ∃ c : K, D.g v 0 = c • toZeroMatrix s 0 :=
  by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun i => ?_⟩
    simp [Data.natDegreeNeEval, homogeneousCoords] at h
    fin_cases i <;> simp [toZeroMatrix, h]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun i => ?_⟩
    simp [Data.natDegreeNeEval, homogeneousCoords] at h
    fin_cases i <;> simp [toZeroMatrix]
    linear_combination h

theorem injectiveInProof_27 (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) : Function.Injective nd := by
  intro v w hvw
  by_contra hNeInProof
  obtain ⟨c, hc⟩ := phaseEqMul D (hg v)
  obtain ⟨c', hc'⟩ := phaseEqMul D (hg w)
  apply D.pairwise_point_ne hNeInProof
  rw [hc, hc', hvw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem finCasesEq_2 (s : OnePoint K) (a : Fin 2) : toZeroMatrix (Λ.up 1 s) 0 a = Λ.φ (toZeroMatrix s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [Frobenius.up, toZeroMatrix]

def dataImage (inj : Function.Injective nd) (f : ℕ) : Data M k :=
  dataInProof ((injectiveInProof_24 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0)

include hg in
theorem dataImageIdentity_3 (f : ℕ) (s : OnePoint K) :
    (dataImage D Λ inj f).saturatedFiltration.fiber (homogeneousCoords (Λ.down f s)) = Λ.Q f • D.saturatedFiltration.fiber (homogeneousCoords s) := by
  induction f generalizing s with
  | zero =>
    have e := natAbsIdentity_4 (dataImage D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [dataImage, dataInProof] using phaseEqMul D (hg v))
      (fun v => by simp [dataImage, dataInProof, oneIdentity_54]) (fun w hw => (hw ⟨w, rfl⟩).elim) (homogeneousCoords s) 1 one_ne_zero
    simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, L2Filtration.natAbsEqX] at e
    simp [e, oneIdentity_54]
  | succ f ih =>
    rw [submodulePowIdentityGe Λ (dataImage D Λ inj f) (dataImage D Λ inj (f + 1))
      (fun v a => by simp [dataImage, dataInProof, ← finCasesEq_2, Frobenius.addIdentity_84])
      (fun v => by simp [dataImage, dataInProof, addEqMul_6, mul_smul]) _ (valueNeZero_4 _),
      ← Frobenius.supportMonomialEq_2, Frobenius.addIdentity_84, ih, addEqMul_6, mul_smul]

include hg in
theorem dataImageIdentity (f : ℕ) : (dataImage D Λ inj f).saturatedFiltration.submonoidEnd_3 Λ f = Λ.Q f • D.saturatedFiltration.submonoidEnd_3 Λ 0 :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by
  rw [SaturatedFiltration.matrixTendstoNhdsUniqueEq, dataImageIdentity_3 D Λ inj hg, submonoidEnd.matrixMatrixIdentityEq, SaturatedFiltration.matrixTendstoNhdsUniqueEq, Frobenius.sIdentity_9]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : OnePointInjInjectiveData N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem dataImageIdentity_2 (f : ℕ) (c : SaturatedFiltration M) : submonoidEnd_5 Λ N z f c = (dataImage D Λ hN.inj f).TotalDegreeTopCondition c / Λ.Q f := by
  rw [submonoidEnd_5, Data.TotalDegreeTopCondition, hN.supportEqHeight, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [SaturatedFiltration.constSubmonoidEndEq, ← hz]
  congr 1
  exact SaturatedFiltration.natAbsInlBoundEq ((dataImage D Λ hN.inj f).det v) c ((dataImage D Λ hN.inj f).int v)

include hg

theorem matrixBound_183 (f : ℕ) (c : SaturatedFiltration M) : submonoidEnd_5 Λ N z f c ≤ conePairing (c.submonoidEnd_3 Λ f) (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.starPos f
  rw [dataImageIdentity_2 D Λ hN hz, div_le_iff₀ hQ]
  calc _ ≤ c.limUnderCofinite (dataImage D Λ hN.inj f).saturatedFiltration := Data.finrankPos _ c
    _ = _ := by
      rw [← SaturatedFiltration.matrixIdentity_123 c _ f (Λ := Λ), dataImageIdentity D Λ hN.inj hg, matrixIdentity_2, mul_comm]

theorem matrixBound_85 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) : submonoidEnd.TotalDegreeTopCondition N z ξ ≤ conePairing ξ (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  obtain ⟨f, c, low, hc, hlowImpl, hle⟩ := tendstoBound_9 N z h
  have hcont : Continuous fun x : submonoidEnd Λ M => conePairing x (D.saturatedFiltration.submonoidEnd_3 Λ 0) :=
    continuousGtMatrix.comp (continuous_id.prodMk continuous_const)
  exact le_of_tendsto_of_tendsto' hlowImpl ((hcont.tendsto ξ).comp hc)
    fun n => (hle n).trans (matrixBound_183 D Λ hg hN hz _ _)

theorem powBoundInProof_308 : radius (D.saturatedFiltration.submonoidEnd_3 Λ 0) ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  have h0 := dataImageIdentity D Λ hN.inj hg 0
  rw [oneIdentity_54, one_smul] at h0
  have e := subLeSubLeftLe N z 0 (dataImage D Λ hN.inj 0).saturatedFiltration (Λ := Λ)
  rw [dataImageIdentity_2 D Λ hN hz, oneIdentity_54, NNReal.coe_one, div_one, Data.onePointInftyEq,
    ← SaturatedFiltration.matrixIdentity_123 _ _ 0 (Λ := Λ), h0, matrixEqPow] at e
  exact e

end OfLeAddMulInfiniteTheory
end BinaryForms
end ArithmeticProofFramework
