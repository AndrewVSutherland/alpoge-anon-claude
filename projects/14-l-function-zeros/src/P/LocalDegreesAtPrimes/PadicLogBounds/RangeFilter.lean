module

public import P.LocalDegreesAtPrimes.PadicLogBounds.MatrixIdentity
public import P.BinaryFormInterpolation.RationalMapPullbacks.PolynomialNode
public import P.BinaryFormInterpolation.NodePolynomials.MatrixEqMul
public import P.GaloisGeometryBaseChange.BaseChangeData.SupportMonomialEqSum
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GenEqAlgebraMap

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def rangeFilter_28 (a : ℕ) (c : Fin k) (n : ℕ) : ℝ :=
  (a : ℝ) ^ (2 * n + 1 - n / k) *
    (∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
      |((F.node (F.mvPolynomialNeZero_3 c n) - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℝ)|) *
    ∏ v, |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| ^ (-((2 * F.intermediateFieldFrame : ℕ) : ℤ))

theorem existsLam_5 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.intermediateFieldFrame))) {idealAddSubmonoid_3 : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ}
    (hPQ : (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) * idealAddSubmonoid_3 = 1) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
            |((F.node (F.mvPolynomialNeZero_3 c n) - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℚ)| ^ (-((2 * F.intermediateFieldFrame : ℕ) : ℤ)) ∧ lam ≠ 0 ∧
      F.matrixInProof_372 a c n * idealAddSubmonoid_3 *
          polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) =
        lam • monomialRow (F.nodeInProof_4 a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n) ∧
      F.matrixInProof_456 a c n * idealAddSubmonoid_3 *
          polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) = 0 := by
  obtain ⟨lam, hlam, mulLeAdd⟩ := F.existsLam_4 ha hu c n
  have hLamNonneg_2 : lam ≠ 0 := by
    rw [← abs_pos, hlam]
    refine mul_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < a by omega)) _)
      (Finset.prod_pos fun m hm => ?_))
      (Finset.prod_pos fun v _ => zpow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (hu _ v))) _)
    rw [abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact fun h => (Finset.mem_filter.mp hm).2 (F.inj h).symm
  refine ⟨lam, hlam, hLamNonneg_2, Matrix.ext_iff_mulVec.mpr fun f => ?_, Matrix.ext_iff_mulVec.mpr fun f => ?_⟩
  · have key := mulLeAdd f (idealAddSubmonoid_3 *ᵥ (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n)
      (k * (2 * F.intermediateFieldFrame)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext u
    cases u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, ← key.2]
    rfl
  · have key := mulLeAdd f (idealAddSubmonoid_3 *ᵥ (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n)
      (k * (2 * F.intermediateFieldFrame)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext m
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply]
    by_cases hm : (m : ℕ) < n
    · rw [← key.1 m hm]
      simp only [Matrix.mulVec, dotProduct, NodeInjInjectiveNodeData.matrixInProof_456, Matrix.of_apply, if_pos hm]
    · simp only [Matrix.mulVec, dotProduct, NodeInjInjectiveNodeData.matrixInProof_456, Matrix.of_apply, if_neg hm, zero_mul,
        Finset.sum_const_zero]

theorem matrixIdentity_876 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.intermediateFieldFrame)) :
    ∃ (G : Matrix (Fin (k * (2 * F.intermediateFieldFrame) - n)) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ)
      (H : Matrix (Fin (k * (2 * F.intermediateFieldFrame))) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ),
      G * polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) = 1 ∧
      (1 - polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) * G) *
        (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = H * F.matrixInProof_456 a c n := by
  obtain ⟨s, hs⟩ := QuotKerEquivRangeSymmApplyImageTheory.matrixEqOne_65 F (a := a) c n (k * (2 * F.intermediateFieldFrame) - n)
    (k * (2 * F.intermediateFieldFrame)) (by omega)
  have hG : intMatrixCast ℚ s *
      polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) = 1 := by
    rw [← QuotKerEquivRangeSymmApplyImageTheory.matrixIdentity_747, ← MatrixDegreeCalculus.castIdentity_3, hs, MatrixDegreeCalculus.oneIdentity_8]
  obtain ⟨H, hH⟩ := QuotKerEquivRangeSymmApplyImageTheory.tEqMul_2 (F.matrixInProof_456 a c n)
    ((1 - polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) *
      intMatrixCast ℚ s) * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a)) fun x hx => by
    obtain ⟨f, hf⟩ := F.matrixIdentity_848 ha hu c hn x fun m hm => by
      have := congrFun hx m
      simpa [NodeInjInjectiveNodeData.matrixInProof_456, Matrix.mulVec, dotProduct, hm] using this
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hG, Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  exact ⟨intMatrixCast ℚ s, H, hG, hH⟩

theorem submoduleSystemBound_20 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.intermediateFieldFrame)) {idealAddSubmonoid_3 : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ}
    (hQP : idealAddSubmonoid_3 * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = 1) :
    (SubmoduleSystem.Sub.comap (F.matrixInProof_456 a c n) ⊥ : A.M.Sub (Fin (2 * F.intermediateFieldFrame) × Fin k)) ≤
      SubmoduleSystem.Sub.map (idealAddSubmonoid_3 * polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n)
        (k * (2 * F.intermediateFieldFrame))) ⊤ := by
  obtain ⟨G, H, -, hH⟩ := matrixIdentity_876 F ha hu c hn
  rw [SubmoduleSystem.Sub.xMembership_4]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3] at hx
  have h1 : arithmeticAction A.M.W (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) x =
      arithmeticAction A.M.W (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) * G)
        (arithmeticAction A.M.W (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) x) := by
    have h2 := congrArg (arithmeticAction A.M.W H) hx
    rw [map_zero, ← arithmeticActionIdentity, ← hH, arithmeticActionIdentity, arithmeticActionIdentity_8, arithmeticActionEqEval] at h2
    exact sub_eq_zero.mp h2
  refine SubmoduleSystem.Sub.specIffTop.mpr ⟨arithmeticAction A.M.W (G * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a)) x, SubmoduleSystem.Sub.xMemSub _, ?_⟩
  rw [arithmeticActionIdentity idealAddSubmonoid_3, arithmeticActionIdentity G, ← arithmeticActionIdentity _ G, ← h1, ← arithmeticActionIdentity idealAddSubmonoid_3, hQP, arithmeticActionEqEval]

theorem submoduleEqSubmoduleSystem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame)))
    {idealAddSubmonoid_3 : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ}
    (hQP : idealAddSubmonoid_3 * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = 1) (hPQ : (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) * idealAddSubmonoid_3 = 1) :
    F.submoduleInProof_106 a c n = F.S ⊓ SubmoduleSystem.Sub.map (idealAddSubmonoid_3 * polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m)
      (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame))) ⊤ := by
  obtain ⟨lam, -, -, -, hb⟩ := existsLam_5 F ha hu c n hPQ
  unfold NodeInjInjectiveNodeData.submoduleInProof_106
  congr 1
  refine le_antisymm (submoduleSystemBound_20 F ha hu c n.2.le hQP) ?_
  rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.comapEqV, ← Matrix.mul_assoc, hb, SubmoduleSystem.Sub.comapSubmoduleEqTop]

theorem submoduleEqMatrix_8 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame)))
    {idealAddSubmonoid_3 : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ}
    (hQP : idealAddSubmonoid_3 * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = 1) (hPQ : (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) * idealAddSubmonoid_3 = 1) :
    (F.submoduleInProof_106 a c n).map (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)).map
      (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame))) := by
  have hn := n.2
  have e1 : (F.S.map (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)))) =
      F.E.sections (k * (2 * F.intermediateFieldFrame)) := by
    rw [← SubmoduleSystem.Sub.hIdentity, QuotKerEquivRangeSymmApplyImageTheory.matrixIdentity_802 F ha, BlockTriangularInvOfBlockTheory.matrixEqMul_42]
  have e2 : (SubmoduleSystem.Sub.map (idealAddSubmonoid_3 * polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n)
      (k * (2 * F.intermediateFieldFrame))) ⊤).map (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = SubmoduleSystem.Sub.map (polyMulMatrix (∏ m ∈ Finset.range n,
        F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame))) (⊤ : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame) - n))) := by
    rw [SubmoduleSystem.Sub.hIdentity, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have e3Impl := QuotKerEquivRangeSymmApplyImageTheory.comapSubmoduleIdentity_85 F ha hu c n (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) (by omega)
  rw [submoduleEqSubmoduleSystem F ha hu c n hQP hPQ, SubmoduleSystem.Sub.comapSubmoduleIdentity hPQ hQP, SubmoduleSystem.Sub.comapSubmoduleIdentity_3,
    ← SubmoduleSystem.Sub.comapSubmoduleIdentity hPQ hQP, ← SubmoduleSystem.Sub.comapSubmoduleIdentity hPQ hQP, e1, e2, ← e3Impl, SubmoduleSystem.Sub.comapSubmoduleEqSub,
    inf_comm]

theorem submoduleIdentity_205 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    F.submoduleInProof_106 a c ((n : ℕ) + 1) = F.submoduleInProof_106 a c n ⊓ SubmoduleSystem.Sub.comap (F.matrixInProof_372 a c n) ⊥ := by
  have key : ∀ (j : ℕ) (x : Fin (2 * F.intermediateFieldFrame) × Fin k → A.M.W), arithmeticAction A.M.W (F.matrixInProof_456 a c j) x = 0 ↔
      ∀ m : Fin (k * (2 * F.intermediateFieldFrame)), (m : ℕ) < j → arithmeticAction A.M.W (F.evalDistinctElim a c) x m = 0 := by
    intro j x
    rw [funext_iff]
    refine forall_congr' fun m => ?_
    by_cases hm : (m : ℕ) < j
    · simp only [arithmeticActionEqSum, NodeInjInjectiveNodeData.matrixInProof_456, Matrix.of_apply, if_pos hm, Pi.zero_apply]
      exact ⟨fun h _ => h, fun h => h hm⟩
    · simp only [arithmeticActionEqSum, NodeInjInjectiveNodeData.matrixInProof_456, Matrix.of_apply, if_neg hm, zero_smul,
        Finset.sum_const_zero, Pi.zero_apply]
      exact ⟨fun _ h => absurd h hm, fun _ => trivial⟩
  have hPolynomialEqInr : ∀ x : Fin (2 * F.intermediateFieldFrame) × Fin k → A.M.W,
      arithmeticAction A.M.W (F.matrixInProof_372 a c n) x = 0 ↔ arithmeticAction A.M.W (F.evalDistinctElim a c) x n = 0 := by
    intro x
    simp only [funext_iff, Unique.forall_iff, Pi.zero_apply, arithmeticActionEqSum, NodeInjInjectiveNodeData.matrixInProof_372, Matrix.of_apply]
  unfold NodeInjInjectiveNodeData.submoduleInProof_106
  rw [inf_assoc]
  congr 1
  ext x
  simp only [SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, key, hPolynomialEqInr]
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact h1 m hm
    · rw [show m = n from Fin.ext hm]
      exact h2

theorem nodeOneNeZero {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    F.E.subalgebraMvPolynomial (atTopElim (F.mvPolynomialEqAeval a w)) := by
  have h := QuotKerEquivRangeSymmApplyImageTheory.nodeInProof_3 F ha hu w (s := 1) one_ne_zero
  simpa [atTopElim, NodeInjInjectiveNodeData.mvPolynomialEqAeval] using h

theorem submoduleEqMatrix_10 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    ((F.submoduleInProof_106 a c n).map (F.matrixInProof_372 a c n) : A.M.Sub Unit) =
      (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)).map (monomialRow (atTopElim (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n))) (k * (2 * F.intermediateFieldFrame) - n)) := by
  obtain ⟨idealAddSubmonoid_3, hQP, hPQ⟩ := QuotKerEquivRangeSymmApplyImageTheory.matrixIdentity_634 F ha
  obtain ⟨lam, -, hLamNonneg_2, mulLeAdd, -⟩ := existsLam_5 F ha hu c n hPQ
  calc ((F.submoduleInProof_106 a c n).map (F.matrixInProof_372 a c n) : A.M.Sub Unit)
      = (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)).map (monomialRow (F.nodeInProof_4 a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n)) := by
        rw [show F.matrixInProof_372 a c n = F.matrixInProof_372 a c n * idealAddSubmonoid_3 * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) by
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← SubmoduleSystem.Sub.hIdentity,
          submoduleEqMatrix_8 F ha hu c n hQP hPQ, SubmoduleSystem.Sub.hIdentity, mulLeAdd,
          SubmoduleSystem.Sub.smulMemMapSmulEq (IsUnit.mk0 lam hLamNonneg_2)]
    _ = _ := rfl

theorem submoduleEqStep {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    ((F.submoduleInProof_106 a c n).map (F.matrixInProof_372 a c n) : A.M.Sub Unit) =
        (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)))).step ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ)) ∧
      FiniteMassSubmoduleSystem.rank ((F.submoduleInProof_106 a c n).map (F.matrixInProof_372 a c n) : A.M.Sub Unit) = F.E.matrixZMod ((k * (2 * F.intermediateFieldFrame)) - n) := by
  have hp := nodeOneNeZero F ha hu (F.mvPolynomialNeZero_3 c n)
  have hidx : F.E.sectionCoeffCountAt ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ)) = k * (2 * F.intermediateFieldFrame) - n := by
    have hn := n.2
    unfold BinaryForms.Data.sectionCoeffCountAt
    rw [show ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ)) =
        (((F.E.sumR : ℤ) - ((k * (2 * F.intermediateFieldFrame) - n - 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine ⟨?_, ?_⟩
  · rw [submoduleEqMatrix_10 F ha hu c n, F.E.stepEqComapDistinct hp, hidx]
  · rw [submoduleEqMatrix_10 F ha hu c n, F.E.matrixZModIdentity_5 hp]

theorem torIdentity_10 (d : ArakelovDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    {idealAddSubmonoid_3 : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (k * (2 * F.intermediateFieldFrame))) ℚ}
    (hQP : idealAddSubmonoid_3 * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = 1) (hPQ : (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) * idealAddSubmonoid_3 = 1)
    (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    tor d (F.submoduleInProof_106 a c n) (F.matrixInProof_372 a c n) =
      tor d (F.submoduleInProof_106 a c n) (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) - tor d (F.submoduleInProof_106 a c ((n : ℕ) + 1)) (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) +
        (F.E.matrixZMod ((k * (2 * F.intermediateFieldFrame)) - n) * Real.log (F.rangeFilter_28 a c n) +
          A.globalImageDefect (monomialRow (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)) ((k * (2 * F.intermediateFieldFrame)) - n)) (F.E.sections ((k * (2 * F.intermediateFieldFrame)) - n))) := by
  have hn := n.2
  obtain ⟨lam, hlam, hLamNonneg_2, mulLeAdd, -⟩ := existsLam_5 F ha hu c n hPQ
  have hp : F.E.subalgebraMvPolynomial (F.nodeInProof_4 a (F.mvPolynomialNeZero_3 c n)) := nodeOneNeZero F ha hu (F.mvPolynomialNeZero_3 c n)
  have hW : A.IsStepGenerated (F.submoduleInProof_106 a c n) := submoduleSystemInf (QuotKerEquivRangeSymmApplyImageTheory.unfoldSubmoduleSystem F) (comapSubmoduleSub _ subInProof_21)
  have hG : A.IsStepGenerated (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)) := finInProof F.E.toData F.E.fin _
  have t1 := torIdentity_3 d hW (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) (F.matrixInProof_372 a c n * idealAddSubmonoid_3)
  rw [show F.matrixInProof_372 a c n * idealAddSubmonoid_3 * (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = F.matrixInProof_372 a c n by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← submoduleIdentity_205 F a c n,
    submoduleEqMatrix_8 F ha hu c n hQP hPQ] at t1
  have t2 := torIdentity_3 d hG (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n)
    (k * (2 * F.intermediateFieldFrame))) (F.matrixInProof_372 a c n * idealAddSubmonoid_3)
  have z1Impl := QuotKerEquivRangeSymmApplyImageTheory.torEqZero F d (a := a) c n (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) (by omega) hG
  have z2Impl := QuotKerEquivRangeSymmApplyImageTheory.torEqZero F d (a := a) c n (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame)) (by omega)
    (submoduleSystemInf hG (comapSubmoduleSub (F.matrixInProof_372 a c n * idealAddSubmonoid_3 * polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m)
      (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame))) subInProof_21))
  have e1 : tor d (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)) (F.matrixInProof_372 a c n * idealAddSubmonoid_3 *
      polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame))) =
        tor d (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)) (monomialRow (F.nodeInProof_4 a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n)) +
          F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * Real.log |(lam : ℝ)| := by
    rw [mulLeAdd, QuotKerEquivRangeSymmApplyImageTheory.torIdentity d hG _ hLamNonneg_2, F.E.matrixZModIdentity_5 hp]
  have e2 : tor d (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)) (monomialRow (F.nodeInProof_4 a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n)) =
      A.globalImageDefect (monomialRow (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n)) (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)) := by
    have h := torIdentity_4 d hG (monomialRow (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n))
    rwa [IsCoprimePadicValIntTheory.castRingHomEq] at h
  have e3Impl : |(lam : ℝ)| = F.rangeFilter_28 a c n := by
    rw [← Rat.cast_abs, hlam, NodeInjInjectiveNodeData.rangeFilter_28]
    push_cast
    ring
  rw [e3Impl] at e1
  linarith

theorem torEqLog (d : ArakelovDegree A) {a : ℕ} (ha : 1 ≤ a) :
    tor d F.S (F.matrixInProof_16 a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.intermediateFieldFrame),
      ((2 * F.intermediateFieldFrame - j : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank ((F.E.z v).step ((F.intermediateFieldFrame : ℝ) - j))) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hkerImpl : F.S ⊓ SubmoduleSystem.Sub.comap (F.matrixInProof_16 a) ⊥ = ⊥ := by
    refine le_antisymm (le_trans inf_le_right ?_) bot_le
    calc SubmoduleSystem.Sub.comap (F.matrixInProof_16 a) ⊥ ≤ SubmoduleSystem.Sub.comap (F.matrixInProof_16 a) (SubmoduleSystem.Sub.comap (QuotKerEquivRangeSymmApplyImageTheory.matrixInProof_614 F a) ⊥) :=
          SubmoduleSystem.Sub.monotoneSetoid _ bot_le
      _ = ⊥ := by rw [SubmoduleSystem.Sub.comapEqV, QuotKerEquivRangeSymmApplyImageTheory.matrixEqOne_54 F ha, SubmoduleSystem.Sub.comapIffValuation_4]
  have hAddBound_18 : F.matrixInProof_16 a = blockDiagonal fun _ : Fin k =>
      diagonal fun j : Fin (2 * F.intermediateFieldFrame) => (a : ℚ) ^ (-((2 * F.intermediateFieldFrame - j : ℕ) : ℤ)) := by
    ext ⟨j, v⟩ ⟨j', v'⟩
    simp only [NodeInjInjectiveNodeData.matrixInProof_16, diagonal_apply, blockDiagonal_apply, Prod.mk.injEq]
    by_cases hvImpl : v = v' <;> by_cases hj : j = j' <;> simp [hvImpl, hj]
  have hvImpl : ∀ v, d.rationalMapDegreeDefect (mulEqPrime (F.E.z v) F.intermediateFieldFrame)
      (diagonal fun j : Fin (2 * F.intermediateFieldFrame) => (a : ℚ) ^ (-((2 * F.intermediateFieldFrame - j : ℕ) : ℤ))) =
      -(Real.log a * ∑ j : Fin (2 * F.intermediateFieldFrame),
        ((2 * F.intermediateFieldFrame - j : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank ((F.E.z v).step ((F.intermediateFieldFrame : ℝ) - j))) := by
    intro v
    unfold mulEqPrime
    rw [UniqueProdBlockDiagonalApplyTheory.supportMonomialEqSum_4 d (fun i => (F.E.fin v).2 _) _ (fun j => zpow_ne_zero _ ha0),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hBMembershipEqLtOfLtOfLe : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    push_cast
    rw [abs_of_pos (zpow_pos hBMembershipEqLtOfLtOfLe _), Real.log_zpow]
    push_cast
    ring
  have hvol : d.rationalMapDegreeDefect F.S (F.matrixInProof_16 a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.intermediateFieldFrame),
      ((2 * F.intermediateFieldFrame - j : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank ((F.E.z v).step ((F.intermediateFieldFrame : ℝ) - j))) := by
    rw [hAddBound_18]
    unfold NodeInjInjectiveNodeData.S
    rw [FromColsSubTheory.submoduleSystemEqSum_3 d (fun v => by unfold mulEqPrime; exact submoduleSystem fun i => (F.E.fin v).2 _),
      Finset.sum_congr rfl fun v _ => hvImpl v, Finset.sum_neg_distrib, Finset.mul_sum]
  unfold tor
  rw [hkerImpl, QuotKerEquivRangeSymmApplyImageTheory.matrixIdentity_802 F ha, d.degEqZero, hvol]
  ring

theorem torEqMatrix_2 (d : ArakelovDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) :
    ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), tor d (F.submoduleInProof_106 a c n) (F.matrixInProof_372 a c n) =
      A.globalImageDefect F.matrixInProof_40 F.S - Real.log a * ∑ v, ∑ j : Fin (2 * F.intermediateFieldFrame),
          ((2 * F.intermediateFieldFrame - j : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank ((F.E.z v).step ((F.intermediateFieldFrame : ℝ) - j)) +
        ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (F.E.matrixZMod ((k * (2 * F.intermediateFieldFrame)) - n) * Real.log (F.rangeFilter_28 a c n) +
          A.globalImageDefect (monomialRow (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)) ((k * (2 * F.intermediateFieldFrame)) - n)) (F.E.sections ((k * (2 * F.intermediateFieldFrame)) - n))) := by
  obtain ⟨idealAddSubmonoid_3, hQP, hPQ⟩ := QuotKerEquivRangeSymmApplyImageTheory.matrixIdentity_634 F ha
  have hSEqRange := QuotKerEquivRangeSymmApplyImageTheory.unfoldSubmoduleSystem F
  have hSeqEqRange : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (tor d (F.submoduleInProof_106 a c n) (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) -
      tor d (F.submoduleInProof_106 a c ((n : ℕ) + 1)) (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a)) =
      tor d (F.submoduleInProof_106 a c 0) (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) -
        tor d (F.submoduleInProof_106 a c (k * (2 * F.intermediateFieldFrame))) (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) :=
    (Fin.sum_univ_eq_sum_range (fun j => tor d (F.submoduleInProof_106 a c j) (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) -
      tor d (F.submoduleInProof_106 a c (j + 1)) (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a)) _).trans (Finset.sum_range_sub' _ _)
  have hS0 : F.submoduleInProof_106 a c 0 = F.S := by
    unfold NodeInjInjectiveNodeData.submoduleInProof_106
    rw [show F.matrixInProof_456 a c 0 = 0 by ext m fIff; simp [NodeInjInjectiveNodeData.matrixInProof_456], SubmoduleSystem.Sub.comapSubmoduleEqTop,
      inf_top_eq]
  have hCsubN : F.submoduleInProof_106 a c (k * (2 * F.intermediateFieldFrame)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    haveI : IsEmpty (Fin (k * (2 * F.intermediateFieldFrame) - k * (2 * F.intermediateFieldFrame))) := by rw [Nat.sub_self]; infer_instance
    calc F.submoduleInProof_106 a c (k * (2 * F.intermediateFieldFrame)) ≤ SubmoduleSystem.Sub.comap (F.matrixInProof_456 a c (k * (2 * F.intermediateFieldFrame))) ⊥ := inf_le_right
      _ ≤ SubmoduleSystem.Sub.map (idealAddSubmonoid_3 * polyMulMatrix (∏ m ∈ Finset.range (k * (2 * F.intermediateFieldFrame)), F.ProjectiveVarietiesCondition_3 a c m)
            (k * (2 * F.intermediateFieldFrame) - k * (2 * F.intermediateFieldFrame)) (k * (2 * F.intermediateFieldFrame))) ⊤ :=
          submoduleSystemBound_20 F ha hu c le_rfl hQP
      _ = ⊥ := by
          rw [SubmoduleSystem.Sub.sIdentity_2 (⊤ : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame) - k * (2 * F.intermediateFieldFrame)))) ⊥,
            SubmoduleSystem.Sub.subEqBot_2]
  have hT0Impl : tor d F.S (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) = A.globalImageDefect F.matrixInProof_40 F.S + tor d F.S (F.matrixInProof_16 a) := by
    have t0 := torIdentity_3 d hSEqRange (F.matrixInProof_16 a) (intMatrixCast ℚ F.matrixInProof_40)
    have hkerImpl : F.S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) ⊥ = ⊥ := by
      refine le_antisymm (le_trans inf_le_right ?_) bot_le
      calc SubmoduleSystem.Sub.comap (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) ⊥ ≤
            SubmoduleSystem.Sub.comap (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a) (SubmoduleSystem.Sub.comap idealAddSubmonoid_3 ⊥) := SubmoduleSystem.Sub.monotoneSetoid _ bot_le
        _ = ⊥ := by rw [SubmoduleSystem.Sub.comapEqV, hQP, SubmoduleSystem.Sub.comapIffValuation_4]
    rw [hkerImpl, QuotKerEquivRangeSymmApplyImageTheory.idealMvPolynomial_34, QuotKerEquivRangeSymmApplyImageTheory.matrixIdentity_802 F ha, torIdentity_4 d hSEqRange] at t0
    linarith
  rw [Finset.sum_congr rfl fun n _ => torIdentity_10 F d ha hu c hQP hPQ n, Finset.sum_add_distrib,
    hSeqEqRange, hS0, hCsubN, QuotKerEquivRangeSymmApplyImageTheory.idealMvPolynomial_34, hT0Impl, torEqLog F d ha]
  ring

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
