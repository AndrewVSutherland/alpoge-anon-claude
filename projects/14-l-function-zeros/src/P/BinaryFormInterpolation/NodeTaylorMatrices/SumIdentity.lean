module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.LogBound
public import P.LocalDegreesAtPrimes.PadicLogBounds.LogBound
public import P.BinaryFormInterpolation.NodeTaylorMatrices.SupportMonomialData
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem mulIdentity_120 : F.E.sumR = k * F.intermediateFieldFrame := by
  show ∑ v, F.E.R v = k * F.intermediateFieldFrame
  simp [F.arrIdentityIdentity]

theorem nodeZModEq (a : ℕ) (w v : Fin k) : F.E.u v (F.mvPolynomialEqAeval a w) = F.u a w v := by
  have h : F.E.existsIsUnitFactorial v 0 0 = 1 ∧ F.E.existsIsUnitFactorial v 0 1 = -F.node v := by
    rw [F.hZModIdentity_3 v]; simp [zMod_9]
  simp only [ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.u, h.1, h.2, NodeInjInjectiveNodeData.mvPolynomialEqAeval, NodeInjInjectiveNodeData.u]
  ring

theorem isCoprimeInProof_11 (a : ℕ) (w : Fin k) : IsCoprime (F.mvPolynomialEqAeval a w).1 (F.mvPolynomialEqAeval a w).2 :=
  ⟨1, -F.node w, by simp only [NodeInjInjectiveNodeData.mvPolynomialEqAeval]; ring⟩

theorem nodeInProof_3 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) : F.E.subalgebraMvPolynomial (atTopElim (F.mvPolynomialEqAeval a w)) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp [atTopElim, NodeInjInjectiveNodeData.mvPolynomialEqAeval] at h2
    omega
  · have e : F.E.natDegreeNeEval v (atTopElim (F.mvPolynomialEqAeval a w)) = ((F.E.u v (F.mvPolynomialEqAeval a w) : ℤ) : ℚ) := by
      simp only [BinaryForms.Data.natDegreeNeEval, F.E.cast v, ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.u, atTopElim, intMatrixCast, Matrix.map_apply]
      push_cast
      ring
    rw [e, nodeZModEq]
    exact_mod_cast hu w v

theorem matrixZModNonneg {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) (e : ℕ) : 0 ≤ F.E.matrixZMod e := by
  rw [← F.E.toData.matrixZModIdentity_5 hp e]
  exact FiniteMassSubmoduleSystem.valueNonneg_5 _

theorem univIdentity (w : Fin k) :
    F.submoduleRatFunc w = ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)| := by
  have hd : F.metricStrictBound w = ∏ v ∈ Finset.univ.erase w, (F.node w - F.node v) := by
    simp [NodeInjInjectiveNodeData.metricStrictBound, NodeInjInjectiveNodeData.univErase, Polynomial.eval_prod]
  rw [NodeInjInjectiveNodeData.submoduleRatFunc, hd, Int.cast_prod, Finset.abs_prod, Real.log_prod]
  intro v hvImpl
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase hvImpl) (F.inj h).symm
  exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))

theorem valueNonneg_39 (w : Fin k) : 0 ≤ F.submoduleRatFunc w := by
  rw [univIdentity]
  refine Finset.sum_nonneg fun v hvImpl => Real.log_nonneg ?_
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase hvImpl) (F.inj h).symm
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)

theorem lamLeExp {H : ℕ} (hH : 1 ≤ H) (elimNode : ∀ v, |F.node v| ≤ H) (w : Fin k) :
    F.submoduleRatFunc w ≤ k * Real.log (2 * H) := by
  have hHImpl : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hl : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  rw [univIdentity]
  calc ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)|
      ≤ ∑ v ∈ Finset.univ.erase w, Real.log (2 * H) := by
        refine Finset.sum_le_sum fun v hvImpl => ?_
        have hNeInProof : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase hvImpl) (F.inj h).symm
        have h1 : (1 : ℝ) ≤ |((F.node w - F.node v : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hNeInProof)
        refine Real.log_le_log (by linarith) ?_
        have h2 : |F.node w - F.node v| ≤ 2 * (H : ℤ) := by
          have := abs_sub (F.node w) (F.node v)
          linarith [elimNode w, elimNode v]
        have h3 : ((|F.node w - F.node v| : ℤ) : ℝ) ≤ ((2 * (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h3 ⊢
        linarith
    _ ≤ ∑ _v : Fin k, Real.log (2 * H) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hl
    _ = k * Real.log (2 * H) := by simp

theorem degEqSum_2 (d : ArakelovDegree A) : d.deg F.S = -∑ v, d.D (F.E.z v) := by
  have hw : ∀ v, A.IsStepGenerated (mulEqPrime (F.E.z v) F.intermediateFieldFrame) := fun v => ArithmeticGaussianGeometry.submoduleSystem fun i => (F.E.fin v).2 _
  rw [NodeInjInjectiveNodeData.S, d.subEqDeg hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hR : BinaryForms.IsIntegerStepWithin (F.E.z v) F.intermediateFieldFrame := F.arrIdentityIdentity v ▸ F.E.int v
  rw [ZeroFreeHalfPlane.iocIdentity_9 d (F.E.fin v) hR, neg_neg, mulEqPrime, d.degIdentity_3 fun i => (F.E.fin v).2 _]
  refine Finset.sum_bij (fun i _ => (F.intermediateFieldFrame : ℤ) - (i : ℕ)) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun b hb => ?_) (fun i _ => ?_)
  · have := i.2
    simp only [Finset.mem_Ioc]
    omega
  · apply Fin.ext
    omega
  · simp only [Finset.mem_Ioc] at hb
    refine ⟨⟨((F.intermediateFieldFrame : ℤ) - b).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · congr 2
    push_cast
    ring

theorem degIdentity_14 (d : ArakelovDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) = ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
      -d.deg ((F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))).step ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ))) := by
  rw [ZeroFreeHalfPlane.IntegralBiUnionFinsetOfRealLeIffLeTheory.rangeIdentity_53 d F.E (isCoprimeInProof_11 F a w) (nodeInProof_3 F ha hu w)]
  have h2 : 2 * F.E.sumR = k * (2 * F.intermediateFieldFrame) := by rw [mulIdentity_120]; ring
  rw [h2, Fin.sum_univ_eq_sum_range (fun n => -d.deg ((F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))).step
      ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.intermediateFieldFrame)),
    ← Finset.sum_range_reflect (fun n => -d.deg ((F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))).step
      ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.intermediateFieldFrame))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : k * (2 * F.intermediateFieldFrame) - (k * (2 * F.intermediateFieldFrame) - 1 - j) - 1 = j := by omega
  simp only [e]

theorem sumIdentity_303 (f : Fin k → ℝ) (n : ℕ) : ∑ c, f (F.mvPolynomialNeZero_3 c n) = ∑ w, f w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c => F.mvPolynomialNeZero_3 c n) (fun c => f (F.mvPolynomialNeZero_3 c n))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f w) (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
    Finset.sum_const, F.univEqOne_4, one_smul]

end ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory
