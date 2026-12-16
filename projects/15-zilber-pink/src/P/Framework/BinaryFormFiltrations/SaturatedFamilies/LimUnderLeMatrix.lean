module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.BotValBotGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section PadicValIntPureTheory
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 limInProof_3 : SaturatedFamily M) (c c' : SaturatedFiltration M)
private theorem stepIdentity_87 (p : K × K) (a : ℝ) : (c.fiber p).step a = (c.step a).fiber p := IsL2Filtration.stepEqApp _ a
private theorem stepIdentity_102 (q : ℕ) (a : ℝ) : (c.supportMemIdeal g hg q).step a = (c.step a).supportMemIdeal g q := IsL2Filtration.stepEqApp _ a
private theorem distIdentity_156 (z z' : M.F) (q : ℕ) : dist (subInProof_25 z q) (subInProof_25 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, distIdentity_37, Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]
variable [Infinite K]
theorem SaturatedFiltration.tendstoGtMatrix_7 :
    Tendsto (fun s : OnePoint K => conePairing (c.fiber (homogeneousCoords s)) (c'.fiber (homogeneousCoords s))) cofinite (𝓝 (c.limUnderCofinite c')) :=
  c.matrixLimUnderEqEq c' ▸ c.tendstoGtMatrix_5 c'
theorem SaturatedFiltration.matrixBound_73 {p : K × K} (hp : p ≠ 0) : c.limUnderCofinite c' ≤ conePairing (c.fiber p) (c'.fiber p) := by
  simpa [← c.matrixLimUnderEqEq] using (oneMulGt (M := M) hp).mulLeMatrix_3 (stepIdentity_87 c p) (stepIdentity_87 c' p)
theorem SaturatedFiltration.powIdentity_8 {p : K × K} (hp : p ≠ 0) : c.limUnderCofinite c = radius (c.fiber p) ^ 2 := by
  simpa [← c.matrixLimUnderEqEq] using (oneMulGt (M := M) hp).mulEqPow_7 (stepIdentity_87 c p)
theorem SaturatedFiltration.tendstoGtMatrix_15 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r) := c.tendstoGtMatrix_10 z
include hg
theorem SaturatedFiltration.mulLeMatrix_7 (q : ℕ) : q * c.limUnderCofinite c' ≤ conePairing (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q) :=
  c.matrixLimUnderEqEq c' ▸ (constIdentityMulIdentityGt hg q).mulLeMatrix_3 (stepIdentity_102 hg c q) (stepIdentity_102 hg c' q)
theorem SaturatedFiltration.powEqMul_10 (q : ℕ) : radius (c.supportMemIdeal g hg q) ^ 2 = q * c.limUnderCofinite c :=
  c.matrixLimUnderEqEq c ▸ ((constIdentityMulIdentityGt hg q).mulEqPow_7 (stepIdentity_102 hg c q)).symm
private theorem SaturatedFiltration.mulIdentity_662 (q : ℕ) : radius (c.supportMemIdeal g hg q) = √q * √(c.limUnderCofinite c) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q), ← c.powEqMul_10 hg q, Real.sqrt_sq (valueNonneg _)]
private theorem SaturatedFiltration.distLeMul_61 (q : ℕ) : dist (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q) ≤ √q * c.matrixStep c' := by
  rw [SaturatedFiltration.matrixStep, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [integrableOnEqIoi, c.powEqMul_10 hg, c'.powEqMul_10 hg]
  nlinarith [c.mulLeMatrix_7 hg c' q]
theorem SaturatedFiltration.addBound_8 (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') := by
  refine rangeStep_10.aLeB_12 (((c.tendstoGtMatrix_2 hg z).add (rangeStep_10.tendstoGtAtTop_17 r)).congr
    fun q => (add_div _ _ _).symm) (c.tendstoGtMatrix_2 hg (z ⊞₂ z')) fun q => ?_
  simp only [distDistIdentityGt, matrixIdentity _ (c.supportMemIdeal g hg q)]
  linarith [c.mulLeMatrix_5 hg hr q, matrixBound (c.supportMemIdeal g hg q) (subInProof_25 z q) (subInProof_42 fun _ => z')]
set_option linter.unusedSectionVars false in
theorem SaturatedFiltration.matrixBound_3 (z : M.F) : c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) := by
  have R := oneMulGt (M := M) (p := onePointMatrix g) fun h => hg <| by
    simp_all [onePointMatrix, Prod.ext_iff, Matrix.det_fin_two]
  rw [c.integralCongrAeFilterUpwardsEq (z := z) (by rw [SaturatedFamily.constEqMatrix_2 hg, L2Filtration.topIdentity_3]), matrixIdentity, R.matrixIdentity_270 (stepIdentity_87 c _)]
  refine c.integralMonoTopLe ?_ ?_ ?_ fun a => SaturatedFamily.matrixBound_3 _ hg z <;>
    simp [SaturatedFamily.constEqMatrix_2 hg, L2Filtration.botEqZero, conePairing, radius, dist_comm,
      R.numberFieldEqOne, R.top]
theorem SaturatedFiltration.subLeDist_7 (z z' : M.F) :
    (c.isIntegralToSubring g z - c.isIntegralToSubring g z') - (c'.isIntegralToSubring g z - c'.isIntegralToSubring g z') ≤ dist z z' * c.matrixStep c' := by
  refine rangeStep_10.aLeB_12 (((c.tendstoGtAtTop_33 hg z' z).sub (c'.tendstoGtAtTop_33 hg z' z)).congr
    fun q => (sub_div _ _ _).symm) (rangeStep_10.tendstoGtAtTop_17 _) fun q => ?_
  have hq := matrixLeDist_3 (subInProof_25 z q) (subInProof_25 z' q) (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q)
  rw [distIdentity_156] at hq
  have := mul_le_mul_of_nonneg_left (c.distLeMul_61 hg c' q) (by positivity : 0 ≤ √q * dist z z')
  simp only [SaturatedFiltration.botValBotGt]
  linarith [rangeStep_10.mulIdentity_361 q (dist z z') (c.matrixStep c')]
theorem SaturatedFiltration.subLeDist (z z' : M.F) : c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) := by
  refine rangeStep_10.aLeB_12 (c.tendstoGtAtTop_33 hg z' z) (rangeStep_10.tendstoGtAtTop_17 _) fun q => ?_
  have h := matrixLeDist (c.supportMemIdeal g hg q) (subInProof_25 z q) (subInProof_25 z' q)
  rw [c.mulIdentity_662 hg, distIdentity_156] at h
  simp only [SaturatedFiltration.botValBotGt, matrixIdentity _ (c.supportMemIdeal g hg q)]
  linarith [rangeStep_10.mulIdentity_361 q (dist z z') √(c.limUnderCofinite c)]
set_option linter.unusedSectionVars false in
theorem SaturatedFiltration.leOfTendstoOfTendstoConstMul : IsGeodesicallyConcave (c.isIntegralToSubring g) := fun x y t ht => by
  refine rangeStep_10.aLeB_12 (u := fun q => (1 - t) * c.botValBotGt hg 0 x q + t * c.botValBotGt hg 0 y q)
    ((((c.tendstoGtMatrix_2 hg x).const_mul (1 - t)).add ((c.tendstoGtMatrix_2 hg y).const_mul t)).congr fun q => by
      unfold SaturatedFiltration.botValBotGt; ring)
    (c.tendstoGtMatrix_2 hg (geodesicPoint x y t)) fun q => ?_
  have h := matrixInProof_147 (c.supportMemIdeal g hg q) (subInProof_25 x q) (subInProof_25 y q) t ht
  rw [← hpStepEq x y q ht] at h
  simp only [SaturatedFiltration.botValBotGt, matrixIdentity _ (c.supportMemIdeal g hg q)]
  linarith
theorem SaturatedFiltration.matrixLeGam (z z' : M.F) :
    c.limUnderCofinite c' - √(dist z z' ^ 2 + c.limUnderCofinite c - 2 * (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) * √(c'.limUnderCofinite c') ≤
      c'.isIntegralToSubring g z' - c'.isIntegralToSubring g z := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((c.tendstoGtAtTop_33 hg z z').const_mul 2)).sqrt).mul_const _)) (c'.tendstoGtAtTop_33 hg z z') ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := rangeStep_10.matrixBound_59 (subInProof_25 z q) (subInProof_25 z' q) (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q)
  have e : dist (subInProof_25 z q) (subInProof_25 z' q) ^ 2 + radius (c.supportMemIdeal g hg q) ^ 2 -
      2 * (conePairing (subInProof_25 z' q) (c.supportMemIdeal g hg q) - conePairing (subInProof_25 z q) (c.supportMemIdeal g hg q)) =
      q * (dist z z' ^ 2 + c.limUnderCofinite c - 2 * (c.botValBotGt hg z z' q / q)) := by
    rw [distIdentity_37, c.powEqMul_10 hg, SaturatedFiltration.botValBotGt]; field_simp
  rw [e, Real.sqrt_mul hq'.le, c'.mulIdentity_662 hg, rangeStep_10.mulIdentity_361] at key
  rw [le_div_iff₀ hq']
  simp only [SaturatedFiltration.botValBotGt] at key ⊢
  nlinarith [c.mulLeMatrix_7 hg c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem SaturatedFamily.subLeMatrix (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) (z : M.F) :
    𝔟.isIntegralToSubring g z - limInProof_3.isIntegralToSubring g z ≤ radius z * √(𝔟.rank + limInProof_3.rank - 2 * (𝔟.degreeOfLeN limInProof_3).rank) := by
  refine rangeStep_10.aLeB_12 (((𝔟.tendstoGtMatrix_2 hg z).sub (limInProof_3.tendstoGtMatrix_2 hg z)).congr
    fun q => (sub_div _ _ _).symm) (rangeStep_10.tendstoGtAtTop_17 _) fun q => ?_
  have R := constIdentityMulIdentityGt (M := M) hg q
  have hJImpl : dist (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) (L2Filtration.ofLatticeElement (limInProof_3.supportMemIdeal g q)) ≤
      √q * √(𝔟.rank + limInProof_3.rank - 2 * (𝔟.degreeOfLeN limInProof_3).rank) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [integrableOnEqIoi, L2Filtration.powIdentity_5, L2Filtration.powIdentity_5, L2Filtration.matrixIdentity_29]
    nlinarith [R.val_eq 𝔟, R.val_eq limInProof_3, R.leInfInfLeLeftLe_2 𝔟 limInProof_3]
  have hq := matrixLeDist_3 (subInProof_25 z q) (subInProof_25 0 q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) (L2Filtration.ofLatticeElement (limInProof_3.supportMemIdeal g q))
  rw [show dist (subInProof_25 z q) (subInProof_25 (0 : M.F) q) = √q * radius z from distIdentity_156 z 0 q] at hq
  have := mul_le_mul_of_nonneg_left hJImpl (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (valueNonneg z))
  linarith [rangeStep_10.mulIdentity_361 q (radius z) √(𝔟.rank + limInProof_3.rank - 2 * (𝔟.degreeOfLeN limInProof_3).rank)]
theorem limUnderLeMatrix (c : SaturatedFiltration M) (z : M.F) (R : ℕ) (hz : IsIntegerStepWithin z R) :
    limUnder cofinite (fun s : K => conePairing z (c.fiber (s, 1))) ≤ c.matrixLimUnder g z R ∧
      c.matrixLimUnder g z R ≤ conePairing z (c.fiber (-g 0 1, g 0 0)) := by
  rw [← c.natAbsInlBoundEq hg hz]
  obtain ⟨r, hr⟩ := c.tendstoGtMatrix_15 z
  have h0 : c.isIntegralToSubring g 0 = 0 := tendsto_nhds_unique (c.tendstoGtMatrix_2 hg 0) (by simp)
  refine ⟨((tendstoGtCofinite_6 (F := fun p => conePairing z (c.fiber p)) hr).limUnder_eq).trans_le ?_, c.matrixBound_3 hg z⟩
  have := c.addBound_8 hg 0 z hr
  rwa [h0, zero_add, boxMidIdentityEq, L2Filtration.constIdentity_2, L2Filtration.constEqNatAbs, L2Filtration.natAbsEqX] at this
end PadicValIntPureTheory
end BinaryForms
end ArithmeticProofFramework
