module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SumLeLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem univIdentity_77 {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInterpolation.NodeInjInjectiveNodeData A k) (v : Fin k) :
    F.metricStrictBound v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  simp [NodeInterpolation.NodeInjInjectiveNodeData.metricStrictBound, NodeInterpolation.NodeInjInjectiveNodeData.univErase, Polynomial.eval_prod]

theorem aevalNeZero_3 {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInterpolation.NodeInjInjectiveNodeData A k) (v : Fin k) : F.metricStrictBound v ≠ 0 := by
  rw [univIdentity_77]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem valueNonneg_39 {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInterpolation.NodeInjInjectiveNodeData A k) (v : Fin k) : 0 ≤ F.submoduleRatFunc v := by
  unfold NodeInterpolation.NodeInjInjectiveNodeData.submoduleRatFunc
  apply Real.log_nonneg
  have h := aevalNeZero_3 F v
  have : (1 : ℤ) ≤ |F.metricStrictBound v| := Int.one_le_abs h
  exact_mod_cast this

theorem lamLeExp {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInterpolation.NodeInjInjectiveNodeData A k) (H : ℕ) (hH : 1 ≤ H)
    (elimNode : ∀ v, |F.node v| ≤ H) (v : Fin k) : F.submoduleRatFunc v ≤ k * Real.log (2 * H) := by
  have hL : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  unfold NodeInterpolation.NodeInjInjectiveNodeData.submoduleRatFunc
  rw [univIdentity_77]
  push_cast
  rw [Finset.abs_prod, Real.log_prod]
  · calc ∑ w ∈ Finset.univ.erase v, Real.log |(F.node v : ℝ) - F.node w|
        ≤ ∑ w ∈ Finset.univ.erase v, Real.log (2 * H) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hNeInProof : (F.node v : ℝ) - F.node w ≠ 0 := by
            have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h =>
              (Finset.ne_of_mem_erase hw) (F.inj h).symm
            exact_mod_cast this
          apply Real.log_le_log (abs_pos.mpr hNeInProof)
          have h1 : |(F.node v : ℝ)| ≤ H := by exact_mod_cast elimNode v
          have h2 : |(F.node w : ℝ)| ≤ H := by exact_mod_cast elimNode w
          calc |(F.node v : ℝ) - F.node w| ≤ |(F.node v : ℝ)| + |(F.node w : ℝ)| := abs_sub _ _
            _ ≤ 2 * H := by linarith
      _ = ((Finset.univ.erase v).card : ℝ) * Real.log (2 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * Real.log (2 * H) := by
          apply mul_le_mul_of_nonneg_right _ hL
          have : (Finset.univ.erase v).card ≤ k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast this
  · intro w hw
    have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm
    exact abs_ne_zero.mpr (by exact_mod_cast this)

theorem sumLeLog_19 {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInterpolation.NodeInjInjectiveNodeData A k) (H : ℕ) (hH : 1 ≤ H)
    (elimNode : ∀ v, |F.node v| ≤ H) : ∑ v, F.submoduleRatFunc v ≤ k ^ 2 * Real.log (2 * H) := by
  calc ∑ v, F.submoduleRatFunc v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
        Finset.sum_le_sum fun v _ => lamLeExp F H hH elimNode v
    _ = k ^ 2 * Real.log (2 * H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem valueNonneg_432 {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInterpolation.NodeInjInjectiveNodeData A k) (v : Fin k) (ℓ : Nat.Primes) :
    0 ≤ F.padicValIntLog_3 v ℓ := by
  unfold NodeInterpolation.NodeInjInjectiveNodeData.padicValIntLog_3
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem natAbsIdentity_31 {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInterpolation.NodeInjInjectiveNodeData A k) (v : Fin k) :
    ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs, F.padicValIntLog_3 v ℓ = F.submoduleRatFunc v := by
  set n := (F.metricStrictBound v).natAbs with hn
  have habs : |(F.metricStrictBound v : ℝ)| = (n : ℝ) := by rw [hn, Nat.cast_natAbs, Int.cast_abs]
  unfold NodeInterpolation.NodeInjInjectiveNodeData.submoduleRatFunc
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p
      = ∑ p ∈ n.primeFactors.filter Nat.Prime, (n.factorization p : ℝ) * Real.log p := by
        rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    _ = ∑ p ∈ (n.primeFactors.subtype Nat.Prime).map (Function.Embedding.subtype _),
          (n.factorization p : ℝ) * Real.log p := by rw [Finset.subtype_map]
    _ = ∑ ℓ ∈ n.primeFactors.subtype Nat.Prime, (n.factorization ℓ : ℝ) * Real.log ℓ :=
        Finset.sum_map _ _ _
    _ = _ := Finset.sum_congr rfl fun ℓ _ => by
        unfold NodeInterpolation.NodeInjInjectiveNodeData.padicValIntLog_3
        rw [Nat.factorization_def _ ℓ.2]
        rfl

theorem valueNonneg_391 {k' : ℕ} {A : ArithmeticGaussianGeometry} (D' : BinaryForms.Data A.M k') (ℓ : Nat.Primes) (x : ZMod ℓ) (q : ℕ) :
    0 ≤ ZeroFreeHalfPlane.ValuationLamCondition ℓ D'.saturatedFiltration x q := by
  unfold ZeroFreeHalfPlane.ValuationLamCondition
  exact MeasureTheory.integral_nonneg fun a => ZeroFreeHalfPlane.vAddIffValuation ℓ (D'.saturatedFiltration.deg a) x q

theorem errNonneg : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (F : NodeInterpolation.NodeInjInjectiveNodeData A k) (a H k' : ℕ)
    (D' : BinaryForms.Data A.M k') (b : ℕ) (err totalDegreeEqElim : ℝ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.intermediateFieldFrame →
    (∀ v, D'.subalgebraMvPolynomial (onePointMatrix (F.E.g v))) → 0 ≤ totalDegreeEqElim → 0 ≤ err →
    (∀ v, dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix (F.E.g v))) ≤ totalDegreeEqElim) →
    (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, ZeroFreeHalfPlane.ValuationLamCondition ℓ D'.saturatedFiltration v q ≤ err) →
    ∃ w : Fin k, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) ≤
      ∑ v, d.D (F.E.z v) + Real.log a * F.endInProof +
        12 * F.intermediateFieldFrame * k ^ 2 * Real.log (2 * H) * (2 * totalDegreeEqElim + b) +
        4 * F.intermediateFieldFrame * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) +
        C * k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        C * k ^ 2 * (2 * F.intermediateFieldFrame : ℕ) * Real.log (2 * a * H * k * (2 * F.intermediateFieldFrame : ℕ)) := by
  obtain ⟨C, hC⟩ := NodeInterpolation.NodeInjInjectiveNodeData.sumLeLog_5
  refine ⟨C, ?_⟩
  intro A d k F a H k' D' b err totalDegreeEqElim ha hH elimNode hu hk' hb finiteIndexInProof_16 hoff hDistStrictBound hErrBound hdist hordImpl
  have spanUniv_33 := hC A d k F a H k' D' b ha hH elimNode hu hk' hb finiteIndexInProof_16 hoff
  have hk0Impl : (0 : ℝ) < k := by
    have := F.two_le
    exact_mod_cast (by omega : 0 < k)
  obtain ⟨w, -, hw⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun w => d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))))
    (g := fun _ => (1 / k : ℝ) * ∑ w, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))))
    ⟨⟨0, by have := F.two_le; omega⟩, Finset.mem_univ _⟩
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hk0Impl.ne', one_mul])
  have hw' : d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) ≤ (1 / k : ℝ) * ∑ w, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) := hw
  refine ⟨w, ?_⟩
  have hS := sumLeLog_19 F H hH elimNode
  have hb0Impl : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hA : 6 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ v, F.submoduleRatFunc v *
      (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix (F.E.g v))) + b) ≤
      12 * F.intermediateFieldFrame * k ^ 2 * Real.log (2 * H) * (2 * totalDegreeEqElim + b) := by
    have h1 : ∑ v, F.submoduleRatFunc v *
        (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix (F.E.g v))) + b) ≤
        (∑ v, F.submoduleRatFunc v) * (2 * totalDegreeEqElim + b) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by linarith [hdist v]) (valueNonneg_39 F v)
    have h2 : (∑ v, F.submoduleRatFunc v) * (2 * totalDegreeEqElim + b) ≤ (k ^ 2 * Real.log (2 * H)) * (2 * totalDegreeEqElim + b) :=
      mul_le_mul_of_nonneg_right hS (by linarith)
    have hR : (0 : ℝ) ≤ 6 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) := by positivity
    calc _ ≤ 6 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ((k ^ 2 * Real.log (2 * H)) * (2 * totalDegreeEqElim + b)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hR
      _ = _ := by push_cast; ring
  have hB : 2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
      F.padicValIntLog_3 v ℓ * ZeroFreeHalfPlane.ValuationLamCondition ℓ D'.saturatedFiltration (F.node v : ZMod ℓ) b ≤
      4 * F.intermediateFieldFrame * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) := by
    have h1 : ∀ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
        F.padicValIntLog_3 v ℓ * ZeroFreeHalfPlane.ValuationLamCondition ℓ D'.saturatedFiltration (F.node v : ZMod ℓ) b ≤ F.submoduleRatFunc v * err := by
      intro v
      rw [← natAbsIdentity_31 F v, Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (valueNonneg_432 F v ℓ)
      exact le_trans (Finset.single_le_sum (f := fun x => ZeroFreeHalfPlane.ValuationLamCondition ℓ D'.saturatedFiltration x b)
        (fun x _ => valueNonneg_391 D' ℓ x b) (Finset.mem_univ (F.node v : ZMod ℓ))) (hordImpl ℓ b)
    have h2 : ∑ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
        F.padicValIntLog_3 v ℓ * ZeroFreeHalfPlane.ValuationLamCondition ℓ D'.saturatedFiltration (F.node v : ZMod ℓ) b ≤ (k ^ 2 * Real.log (2 * H)) * err :=
      calc _ ≤ ∑ v, F.submoduleRatFunc v * err := Finset.sum_le_sum fun v _ => h1 v
        _ = (∑ v, F.submoduleRatFunc v) * err := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hS hErrBound
    have hc : (0 : ℝ) ≤ 2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) / ((k' : ℝ) * b) := by positivity
    calc _ ≤ 2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) / ((k' : ℝ) * b) * ((k ^ 2 * Real.log (2 * H)) * err) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by push_cast; ring
  linarith [spanUniv_33, hw', hA, hB]

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
