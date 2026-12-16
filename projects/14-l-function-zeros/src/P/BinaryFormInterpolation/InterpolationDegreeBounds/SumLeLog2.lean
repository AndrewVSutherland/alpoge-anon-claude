module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NodeModLt
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SumLeLog
public import P.BinaryFormInterpolation.NodePolynomials.DeltaLeMatrix
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.ValuationIdentityNonneg
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NNRealEqZero
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.HqGeOfTendsto
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace NodeInjInjectiveNodeData

theorem sumLeLog_21 : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (F : NodeInjInjectiveNodeData A k) (a H : ℕ) (c : SaturatedFiltration A.M)
    (κ : ℝ) (b : ℕ) (a' : Fin k → A.M.F),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 0 < κ → 1 ≤ b → b ∣ 2 * F.intermediateFieldFrame →
      (1 / k : ℝ) * ∑ w, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.endInProof +
          6 * (2 * F.intermediateFieldFrame : ℕ) * ∑ v, F.submoduleRatFunc v * distInProof_6 c (F.E.g v) κ b (F.E.z v) (a' v) +
          2 * (2 * F.intermediateFieldFrame : ℕ) / (κ * b) * ∑ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
            F.padicValIntLog_3 v ℓ * ZeroFreeHalfPlane.ValuationLamCondition ℓ c (F.node v : ZMod ℓ) b +
          C * k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.intermediateFieldFrame : ℕ) * Real.log (2 * a * H * k * (2 * F.intermediateFieldFrame : ℕ)) := by
  obtain ⟨C, hC⟩ := sumLeLog_9
  refine ⟨C, fun A d k F a H c κ b a' ha hH hn hu hκ hb finiteIndexInProof_16 => ?_⟩
  have hNode_2 : ∀ v ℓ, 0 ≤ F.padicValIntLog_3 v ℓ := fun v ℓ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  obtain ⟨θ, hValuePos_26, hBStrictBound, hθ⟩ := AddSubmonoidIsFormCondition.valuationIdentityNonneg_3 c hκ hb F.intermediateFieldFrame F.node (fun v ℓ => F.padicValIntLog_3 v ℓ) hNode_2
    (fun v => FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs)
  have hdisc : ∀ v, F.metricStrictBound v ≠ 0 := by
    intro v
    unfold NodeInjInjectiveNodeData.metricStrictBound NodeInjInjectiveNodeData.univErase
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro w hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hw (F.inj h).symm
  have hΛ : ∀ v, 0 ≤ F.submoduleRatFunc v := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hdisc v))
  have hB : Antitone (stepInProof_8 c κ F.intermediateFieldFrame θ) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact c.anti (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hfin : ∀ i, (stepInProof_8 c κ F.intermediateFieldFrame θ i).HasFiniteDegree := fun i => c.deg _
  have hloc := F.deltaLeMatrix d hb finiteIndexInProof_16 hB hfin
  have polynomialPadicAlgCl_2 := hC A d k F a H ha hH hn hu
  have hz : ∀ v, IsIntegerStepWithin (F.E.z v) F.intermediateFieldFrame := fun v => by
    have h := F.E.int v
    rwa [F.arrIdentityIdentity v] at h
  have hSupIdentity : ∀ v, _ := fun v => distBound_251 A.mass c (F.E.det v) hκ hb finiteIndexInProof_16 hValuePos_26 hBStrictBound (hz v) (a' v)
  have hΔ : ∀ v, 0 ≤ distInProof_6 c (F.E.g v) κ b (F.E.z v) (a' v) := fun v => by
    unfold distInProof_6
    positivity
  have hR : (0 : ℝ) ≤ ((2 * F.intermediateFieldFrame : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ v, F.submoduleRatFunc v * radius (F.logDetEqMax v) ^ 2 ≤ iccImage_2 F.intermediateFieldFrame b (stepInProof_8 c κ F.intermediateFieldFrame θ) * ∑ v, F.submoduleRatFunc v +
      2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ v, F.submoduleRatFunc v * distInProof_6 c (F.E.g v) κ b (F.E.z v) (a' v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := mul_le_mul_of_nonneg_left (hSupIdentity v).2 (hΛ v)
    have hzs : F.logDetEqMax v = (F.E.z v).shift F.intermediateFieldFrame := rfl
    rw [hzs]
    nlinarith [h]
  have h2 : 2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ v, F.submoduleRatFunc v * F.delta b (stepInProof_8 c κ F.intermediateFieldFrame θ) v ≤
      2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ v, F.submoduleRatFunc v * distInProof_6 c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hSupIdentity v).1 (hΛ v))
      (by positivity)
  have h3 : 0 ≤ ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ v, F.submoduleRatFunc v * distInProof_6 c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_nonneg hR (Finset.sum_nonneg fun v _ => mul_nonneg (hΛ v) (hΔ v))
  have h4 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ))
  have h5 : 2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ((∑ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
        F.padicValIntLog_3 v ℓ * ZeroFreeHalfPlane.ValuationLamCondition ℓ c (F.node v : ZMod ℓ) b) / (κ * b)) =
      2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) / (κ * b) * ∑ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
        F.padicValIntLog_3 v ℓ * ZeroFreeHalfPlane.ValuationLamCondition ℓ c (F.node v : ZMod ℓ) b := by ring
  linarith [polynomialPadicAlgCl_2, hloc, h1, h2, h3, h4, h5]

theorem sumLeLog_5 : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (F : NodeInjInjectiveNodeData A k) (a H : ℕ) (k' : ℕ)
    (D' : BinaryForms.Data A.M k') (b : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.intermediateFieldFrame →
    (∀ v, D'.subalgebraMvPolynomial (onePointMatrix (F.E.g v))) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.endInProof +
          6 * (2 * F.intermediateFieldFrame : ℕ) * ∑ v, F.submoduleRatFunc v *
            (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix (F.E.g v))) + b) +
          2 * (2 * F.intermediateFieldFrame : ℕ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
            F.padicValIntLog_3 v ℓ * ZeroFreeHalfPlane.ValuationLamCondition ℓ D'.saturatedFiltration (F.node v : ZMod ℓ) b +
          C * k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.intermediateFieldFrame : ℕ) * Real.log (2 * a * H * k * (2 * F.intermediateFieldFrame : ℕ)) := by
  obtain ⟨C, hC⟩ := sumLeLog_21
  refine ⟨C, fun A d k F a H k' D' b ha hH hn hu hk' hb finiteIndexInProof_16 hoff => ?_⟩
  have hk0Impl : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have h := hC A d k F a H D'.saturatedFiltration (k' : ℝ) b (fun v => ((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix (F.E.g v)))
    ha hH hn hu hk0Impl hb finiteIndexInProof_16
  have oneLeExpExp : ∀ v, distInProof_6 D'.saturatedFiltration (F.E.g v) (k' : ℝ) b (F.E.z v)
      (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix (F.E.g v))) =
        2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix (F.E.g v))) + b := by
    intro v
    unfold distInProof_6
    have hc := SubmonoidMatrixSubmoduleIdealData.nNRealEqZero A.mass D' hk' (F.E.det v) (hoff v)
    push_cast at hc ⊢
    rw [hc]
    ring
  simp only [oneLeExpExp] at h
  exact h

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
