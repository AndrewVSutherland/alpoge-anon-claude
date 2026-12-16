module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.OfApply
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Measure

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : CardMonoCondition E E}
  (h : TagMatrixIccData r) {ρ : PreorderSubMonotoneTagData r} (W : AddMonoidAlgebraCondition ρ)
include h

theorem stepIdentity_75 (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (existsLogCard h W (y • e)).step b = (existsLogCard h W e).step (b / y) := by
  rw [stepEqRead, stepEqRead, ← powIdentity_32 _ e hy (b / y), mul_div_cancel₀ b hy.ne']

theorem measureIdentity_32 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    L2Filtration.jointRankMeasure (existsLogCard h W (s • ξ)) (existsLogCard h W (t • η)) =
      (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)).map fun p => (s * p.1, t * p.2) := by
  refine L2Filtration.measureIdentity _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    stepIdentity_75 h W ξ hs, stepIdentity_75 h W η ht, ← L2Filtration.jointRankMeasure_Ici_prod_Ici]
  congr 1
  ext p
  simp [Prod.le_def, div_le_iff₀' hs, div_le_iff₀' ht]

theorem mulIdentity_688 (e : E) {y : ℝ} (hy : 0 < y) :
    (existsLogCard h W (y • e)).rankMeasure = (existsLogCard h W e).rankMeasure.map (y * ·) := by
  refine L2Filtration.measureExtOfIciEq _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, stepIdentity_75 h W e hy,
    ← L2Filtration.rankMeasure_Ici_eq_val_step]
  congr 1
  ext x
  simp [div_le_iff₀' hy]

theorem tailNegRealGt (e : E) : (existsLogCard h W (-e)).rankMeasure = (existsLogCard h W e).rankMeasure.map fun x => -x := by
  have low : ∀ b, (existsLogCard h W e).rankMeasure.real (Iio b) = 1 - computableGtTail ρ e b := fun b => by
    rw [L2Filtration.realEqStep_2, subEqOne_4 h, stepEqRead, readIdentity_2]
  have pre : ∀ c, (fun x : ℝ => -x) ⁻¹' Ici c = Iic (-c) := fun c => by
    ext x
    simp
  apply measureExtOfIciEq_3 <;> intro c c' hc <;>
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, pre, realIdentity_3]
  · calc computableGtTail ρ (-e) c' ≤ 1 - computableGtTail ρ e (-c) := by
          have := addLeOne_2 h ρ e (neg_lt_neg hc)
          rw [neg_neg] at this
          linarith
      _ = _ := (low _).symm
      _ ≤ _ := measureReal_mono Iio_subset_Iic_self
  · calc _ ≤ (existsLogCard h W e).rankMeasure.real (Iio (-c)) :=
          measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))
      _ ≤ computableGtTail ρ (-e) c := by
          have := oneLeAdd h ρ e (-c)
          rw [neg_neg] at this
          linarith [low (-c)]

theorem eNNRealIdentity_13 (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(existsLogCard h W e).rankMeasure =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ e : E, ∀ t > (0 : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(existsLogCard h W e).rankMeasure =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := eNNRealIdentity_5 h W (t • e)
    rwa [mulIdentity_688 h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul,
      Real.norm_of_nonneg ht.le] at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (-t) (neg_pos.2 ht)
    rw [tailNegRealGt, lintegral_map (by fun_prop) (by fun_prop), norm_neg, neg_mul,
      neg_sq] at this
    simpa using this
  · simp
  · exact pos e t ht

theorem integrableGtExp (e : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (existsLogCard h W e).rankMeasure :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (.of_forall fun _ => (Real.exp_pos _).le)).1 (by simp [eNNRealIdentity_13])

theorem expIdentity_145 (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(existsLogCard h W e).rankMeasure = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), eNNRealIdentity_13, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem gaussianRealIdentity_4 (e : E) : (existsLogCard h W e).rankMeasure = (gaussianReal 0 1).map (‖e‖ * ·) := by
  have := allIntegrableExpSetEq (μ := (existsLogCard h W e).rankMeasure) (μ' := gaussianReal 0 1) (X := id)
    (Y := (‖e‖ * ·)) measurable_id (by fun_prop) (integrableGtExp h W e) (by
      ext t
      simp only [mgf, id, ← mul_assoc, expIdentity_145, expIdentity_39])
  rwa [Measure.map_id] at this

theorem valueEqZero_766 (e : E) : (existsLogCard h W e).firstMoment = 0 := by
  rw [L2Filtration.firstMoment, gaussianRealIdentity_4, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem stepEqRead_2 (ξ η : E) (a b : ℝ) : (existsLogCard h W ξ).step a ⊓ (existsLogCard h W η).step b =
    W.read Unit (ρ.zMemRange ξ a ⟨0, 0⟩ ⊓ ρ.zMemRange η b ⟨0, 0⟩) := by
  rw [stepEqRead, stepEqRead, readIdentity W (leSupRightLe _ _ _ _) (leRflLe _ _ _ _)
    (leSupRightLe _ _ _ _) (leRflLe _ _ _ _)]

theorem addEqMeasure (ξ η : E) :
    (existsLogCard h W (ξ + η)).rankMeasure = (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)).map fun p => p.1 + p.2 :=
  L2Filtration.addIdentity_180 (fun a b => by
      rw [stepEqRead_2, stepEqRead]
      exact (W.read Unit).monotone (h.addBound_163 ρ ξ η 0 a b))
    (by simp [valueEqZero_766])

theorem measureEqExp (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    expInProof_35 (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := expIdentity_145 h W (s • ξ + t • η) 1
  rw [addEqMeasure, measureIdentity_32 h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa [expInProof_35] using this

theorem measureInProof_16 (ξ η : E) : IntegrableExpCondition (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) := by
  refine monoFunProp (fun s => ?_) (fun t => ?_)
  · have := integrableGtExp h W ξ s
    rwa [← L2Filtration.map_fst_jointRankMeasure _ (existsLogCard h W η), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  · have := integrableGtExp h W η t
    rwa [← L2Filtration.map_snd_jointRankMeasure (existsLogCard h W ξ), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this

theorem measureIdentity_22 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η) = measureInProof_5 p q s := by
  refine measureExtOfCharFunDualEq (measureInProof_16 h W ξ η) (measureInProof_9 p q s) fun a ha b hb => ?_
  rw [measureEqExp h W ξ η ha hb, expIdentity_24, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  linear_combination (-a ^ 2) * hp - 2 * a * b * hq - b ^ 2 * hs

end ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory
