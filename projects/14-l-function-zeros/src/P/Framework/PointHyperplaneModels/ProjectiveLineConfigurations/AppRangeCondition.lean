module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.CardOnePoint

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms PerfectRingInfiniteTheory_2
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
theorem rangeConditionSubsetRflGt {k : ℕ} (D : Data M k) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : onePointData N z R s = D.saturatedFiltration.fiber (homogeneousCoords s) := by
  exact (RangeCondition_3.rangeConditionSubsetRflGt (nd := ⟨nd, injectiveInProof_27 D hg⟩) hN z s R).trans
    (reflElimEq _ (fun v => z (nd v)) R s D hg fun v => by rw [← hz v, ((D.int v).mono (hR v)).zIdentity]).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M) (s : OnePoint K)
private theorem canonicalHeightsIdentity_2 : frobeniusLimit p N z s = haveILimUnder_2 p (cardOnePoint_2 N) (fun v => z (cardOnePoint_2 N v)) s := (rangeCondition N).rangeConditionGt z s p
omit [Infinite K] in
theorem inftyMapPow [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    pNeNatDegree p e (onePointEmbedding (K := K) p v) = onePointEmbedding p v ∧ (Frobenius.ofPerfectRing K p).up e (onePointEmbedding (K := K) p v) = onePointEmbedding p v := by
  have up : (Frobenius.ofPerfectRing K p).up e (onePointEmbedding (K := K) p v) = onePointEmbedding p v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe a =>
      exact congrArg some <| Function.iterate_fixed (f := ⇑(frobeniusEquiv K p))
        (by rw [frobeniusEquiv_apply, frobenius_def, ← map_pow, ZMod.pow_card]) e
  exact ⟨(congrArg (pNeNatDegree p e) up).symm.trans (Frobenius.sIdentity_7 ..), up⟩
theorem tendstoAtTop_5 : Tendsto (frobeniusFiber (Frobenius.ofPerfectRing K p) N z s) atTop (𝓝 (frobeniusLimit p N z s)) := by
  rw [(rangeCondition N).onePointEmbeddingGt, canonicalHeightsIdentity_2]; exact tendstoAtTop_7 p ..
theorem rangeConditionDataEq {R : ℕ} (hz : ∀ v ∈ N, IsIntegerStepWithin (z v) R) : frobeniusLimit p N z s = onePointData N z R s := by
  rw [canonicalHeightsIdentity_2, (rangeCondition N).rangeConditionSubsetRflGt]
  exact powIdentityPowZeroEq p _ _ s fun i => hz _ ((rangeCondition N).zModIff i)
theorem singleLeSumZeroLeEq {k : ℕ} (D : Data M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : frobeniusLimit p N z s = D.saturatedFiltration.fiber (homogeneousCoords s) := by
  have hR : ∀ v, D.R v ≤ D.sumR := fun v => Finset.single_le_sum (by simp) (by simp)
  refine (rangeConditionDataEq p N z s fun v hvImpl => ?_).trans (rangeConditionSubsetRflGt D N z _ nd hN hg hz hR s)
  obtain ⟨i, rfl⟩ := (hN v).1 hvImpl
  exact hz i ▸ (D.int i).mono (hR i)
theorem rangeConditionOnePointEq (h : ∀ v ∈ N, z v = z' v) : frobeniusLimit p N z s = frobeniusLimit p N z' s := by
  simp only [canonicalHeightsIdentity_2, h _ ((rangeCondition N).zModIff _)]
theorem offRangeConditionEq {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    frobeniusLimit p N' z s = frobeniusLimit p N z s := by
  obtain ⟨e, hn, out⟩ := (rangeCondition N).strictMonoEqValuation (rangeCondition N') h
  rw [(rangeCondition N').rangeConditionGt z s p, canonicalHeightsIdentity_2]
  exact levelEq p _ _ s e hn (by simp [hn]) fun w hw => h0 _ ((rangeCondition N').zModIff w) (out w hw)
theorem distBound_8 : dist (frobeniusLimit p N z s) (frobeniusLimit p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [canonicalHeightsIdentity_2, canonicalHeightsIdentity_2, (rangeCondition N).supportEqHeight]; exact distBound_157 p ..
theorem valueEqZero_45 : frobeniusLimit p N (fun _ => (0 : OneCoordFiltration M)) s = 0 := by
  rw [offRangeConditionEq p _ s (Finset.empty_subset N) fun _ _ _ => rfl, canonicalHeightsIdentity_2]
  exact valueEqZero_315 p ..
theorem sumBound_5 : radius (frobeniusLimit p N z s) ≤ ∑ v ∈ N, radius (z v) := by
  simpa only [radius, valueEqZero_45] using distBound_8 p N z (fun _ => 0) s
theorem matrixBound_6 (u : OneCoordFiltration M) : ∑ v ∈ N, conePairing (z v) u ≤ conePairing (frobeniusLimit p N z s) u := by
  rw [canonicalHeightsIdentity_2, (rangeCondition N).supportEqHeight]; exact matrixBound_92 p _ _ s u
theorem sumIdentity_12 : (frobeniusLimit p N z s).firstMoment = ∑ v ∈ N, (z v).firstMoment := by
  rw [canonicalHeightsIdentity_2, (rangeCondition N).supportEqHeight]; exact sumIdentity_157 p ..
theorem rangeConditionOnePointEq_2 (s' : OnePoint K) : (frobeniusLimit p N z s).rankMeasure = (frobeniusLimit p N z s').rankMeasure := by
  rw [canonicalHeightsIdentity_2, canonicalHeightsIdentity_2]; exact stepBoundInvNeZeroEq p _ _ s s'
theorem sqEqSqValueNonnegEq (s' : OnePoint K) : radius (frobeniusLimit p N z s) = radius (frobeniusLimit p N z s') := by
  have h := congrArg (fun μ : Measure ℝ => ∫ a, a ^ 2 ∂μ) (rangeConditionOnePointEq_2 p N z s s')
  simp only [← L2Filtration.powEqIntegral] at h
  exact (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 h
theorem stepBoundInProof_9 (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (frobeniusLimit p N z s).step a ≤ (frobeniusLimit p N z' s).step a := by
  rw [canonicalHeightsIdentity_2, canonicalHeightsIdentity_2]
  exact memOfTendstoProdMkNhdsLe p _ _ _ s (fun i => h _ ((rangeCondition N).zModIff i)) a
theorem natAbsIdentity_7 (c : OnePoint K → ℝ) :
    frobeniusLimit p N (fun v => (z v).shift (c v)) s = (frobeniusLimit p N z s).shift (∑ v ∈ N, c v) := by
  rw [canonicalHeightsIdentity_2, canonicalHeightsIdentity_2, (rangeCondition N).supportEqHeight]; exact natAbsIdentity_17 p _ _ s _
theorem injInjectiveEq [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : frobeniusLimit p {a, b} z s = z a ⊞₂ z b := by
  let nd : Fin 2 ↪ OnePoint K := ⟨![a, b], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hr : RangeCondition_3 nd {a, b} := fun v => by simp [nd, Fin.exists_fin_two, @eq_comm _ v]; rfl
  rw [hr.rangeConditionGt]; exact tendstoNhdsUniqueContinuousGtEq p ..
theorem rangeConditionInjectiveOfEq (a : OnePoint K) : frobeniusLimit p {a} z s = z a := by
  have hr : RangeCondition_3 (⟨fun _ => a, fun _ _ _ => Subsingleton.elim ..⟩ : Fin 1 ↪ OnePoint K) {a} := fun v => by
    simp [@eq_comm _ v]; rfl
  rw [hr.rangeConditionGt]; exact tendstoNhdsUniqueLabEq p ..
theorem imageEqPow [DecidableEq (OnePoint K)] (e : ℕ) :
    frobeniusLimit p (N.image (pNeNatDegree p e)) (fun v => (p : ℝ≥0) ^ e • z ((Frobenius.ofPerfectRing K p).up e v)) (pNeNatDegree p e s) =
      (p : ℝ≥0) ^ e • frobeniusLimit p N z s := by
  have hr : RangeCondition_3 ((cardOnePoint_2 N).trans (onePoint_14 (Frobenius.ofPerfectRing K p) e)) (N.image (pNeNatDegree p e)) := (rangeCondition N).rangeConditionImage _
  rw [hr.rangeConditionGt, canonicalHeightsIdentity_2]
  simpa only [Function.Embedding.trans_apply, onePoint_14, Function.Embedding.coeFn_mk, Frobenius.sIdentity_5, powIdentity_74] using
    onePointIdentity_27 p (cardOnePoint_2 N) (fun i => z (cardOnePoint_2 N i)) s e
theorem powIdentity_16 [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => (p : ℝ≥0) ^ e • z v) (pNeNatDegree p e s) =
      (p : ℝ≥0) ^ e • frobeniusLimit p (C.map (onePointEmbedding p)) z s := by
  classical
  have hC : (C.map (onePointEmbedding p)).image (pNeNatDegree p e) = C.map (onePointEmbedding (K := K) p) := by ext w; simp [inftyMapPow]
  rw [← imageEqPow, hC]
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [(inftyMapPow p e u).2]
theorem imageIdentity [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    frobeniusLimit p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = frobeniusLimit p N z s := by
  have hr : RangeCondition_3 ((cardOnePoint_2 N).trans ⟨_, MulAction.injective γ⟩) (N.image (γ • ·)) := (rangeCondition N).rangeConditionImage _
  rw [hr.rangeConditionGt, canonicalHeightsIdentity_2]
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, inv_smul_smul]
  exact levelRootEq p _ _ s γ fun _ => rfl
theorem appRangeCondition {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    frobeniusLimit p N (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v)) s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (frobeniusLimit p N z s) := by
  rw [canonicalHeightsIdentity_2, canonicalHeightsIdentity_2]; exact appCone_3 p _ _ s φ hφ
end ArithmeticProofFramework.ResidueGeometry
