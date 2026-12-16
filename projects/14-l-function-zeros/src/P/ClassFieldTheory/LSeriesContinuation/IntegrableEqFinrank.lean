import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp
import P.ClassFieldTheory.LSeriesContinuation.IsRealInfinitePlace
import P.ClassFieldTheory.LSeriesContinuation.IntegrableEqNrComplexPlaces
import P.ClassFieldTheory.LSeriesContinuation.LogSpaceEqENNReal
import P.ClassFieldTheory.LSeriesContinuation.LogSpaceLeR

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical


private lemma infinitePlaceEqSum (A : Finset {v : InfinitePlace K // v.IsReal})
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    ext v
    simp
  rw [hf, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.Embedding.coe_subtype]
  ring

private lemma expEqAdd_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    ((Real.exp τ : ℝ) : ℂ) * (((Real.exp τ : ℝ) : ℂ) ^ (finrankCard_2 K A s - 1) *
      (polyInProof_4 A y * cexpInProof A a (fun v ↦ Real.exp τ * expInProof_37 y v))) =
      embeddingOfIsRealExp A s a (fun v ↦ τ + infinitePlaceMult_6 y v) := by
  have hNeInProof : ((Real.exp τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos τ).ne'
  rw [cpow_def_of_ne_zero hNeInProof, ← Complex.ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hsum : ∑ v : InfinitePlace K, ((v.mult : ℂ) * s / 2 +
      (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) *
      ((τ + infinitePlaceMult_6 y v : ℝ) : ℂ) =
      finrankCard_2 K A s * τ + ∑ w ∈ A, ((infinitePlaceMult_6 y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, infinitePlaceEqSum]
    simp_rw [Complex.ofReal_add, add_div]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (infinitePlaceMult_6 y v : ℂ)) =
        (Module.finrank ℚ K : ℂ) * s / 2 * τ := by
      have hm : ∑ v : InfinitePlace K, ((v.mult : ℝ) * infinitePlaceMult_6 y v : ℝ) = 0 :=
        infinitePlaceEqZero_9 y
      have hm' : ∑ v : InfinitePlace K, (v.mult : ℂ) * (infinitePlaceMult_6 y v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hm
      have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
        rw [← InfinitePlace.sum_mult_eq]
        push_cast
        rfl
      calc ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (infinitePlaceMult_6 y v : ℂ))
          = (s / 2 * τ) * ∑ v : InfinitePlace K, (v.mult : ℂ) +
            s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (infinitePlaceMult_6 y v : ℂ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ = _ := by rw [hn, hm']; ring
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    unfold finrankCard_2
    ring
  unfold embeddingOfIsRealExp polyInProof_4 cexpInProof
  rw [hsum]
  push_cast
  simp_rw [← Complex.ofReal_exp]
  rw [← Complex.exp_sum, Complex.exp_add (finrankCard_2 K A s * τ), Complex.ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((expInProof_37 y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (infinitePlaceMult_6 y x : ℂ)) := by
    intro x
    rw [expInProof_37, Complex.ofReal_exp, Complex.exp_add]
  simp_rw [hu]
  have he : cexp ((τ : ℂ) * (finrankCard_2 K A s - 1)) = cexp (finrankCard_2 K A s * τ) / cexp (τ : ℂ) := by
    rw [← Complex.exp_sub]
    ring_nf
  rw [he]
  field_simp

private noncomputable def nNReal_4 (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma measurableNNReal_2 : Measurable nNReal_4 :=
  Real.measurable_exp.real_toNNReal

private lemma volumeIdentity_16 :
    (volume.withDensity (fun τ ↦ (nNReal_4 τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
    Measure.restrict_apply hS]
  have himgImpl : S ∩ Set.Ioi 0 = Real.exp '' (Real.exp ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨Real.log x, by simpa [Real.exp_log (Set.mem_Ioi.mp hx0)] using hx,
        Real.exp_log (Set.mem_Ioi.mp hx0)⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hτ, Real.exp_pos τ⟩
  rw [himgImpl, ← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul
    (Real.measurable_exp hS) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  congr 1
  funext x
  simp [nNReal_4, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]

private lemma measurableEmbeddingExp : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
    (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log
    (fun x ↦ Real.log_exp x)

private lemma volumeIdentity_10 :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (nNReal_4 p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  rw [← volumeIdentity_16, ← prod_withDensity_left (measurableNNReal_2.coe_nnreal_ennreal : Measurable
    (fun τ ↦ (nNReal_4 τ : ENNReal))), ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

theorem integrableEqFinrank (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (finrankCard_2 K A s - 1) *
        (polyInProof_4 A p.2 * cexpInProof A a (fun v ↦ p.1 * expInProof_37 p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (finrankCard_2 K A s - 1) *
        (polyInProof_4 A p.2 * cexpInProof A a (fun v ↦ p.1 * expInProof_37 p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * gammaNrRealPlaces_2 A s * embeddingOfIsReal A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, hvalImpl⟩ := integrableEqNrComplexPlaces A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ nNReal_4 p.1) :=
    measurableNNReal_2.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    measurableEmbeddingExp.prodMap MeasurableEmbedding.id
  have key : ∀ p : ℝ × logSpace K, nNReal_4 p.1 • (((Real.exp p.1 : ℝ) : ℂ) ^
      (finrankCard_2 K A s - 1) * (polyInProof_4 A p.2 * cexpInProof A a
        (fun v ↦ Real.exp p.1 * expInProof_37 p.2 v))) =
      embeddingOfIsRealExp A s a (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v) := by
    intro p
    rw [NNReal.smul_def, Complex.real_smul, nNReal_4, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact expEqAdd_2 A s a p.1 p.2
  rw [volumeIdentity_10]
  constructor
  · rw [hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas]
    refine ((integrableIff_2 _).mpr hint).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (key p).symm
  · rw [hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
    have hc : ∫ p : ℝ × logSpace K, nNReal_4 p.1 • (fun q : ℝ × logSpace K ↦ (q.1 : ℂ) ^
        (finrankCard_2 K A s - 1) * (polyInProof_4 A q.2 * cexpInProof A a
          (fun v ↦ q.1 * expInProof_37 q.2 v))) (Prod.map Real.exp id p)
          ∂((volume : Measure ℝ).prod (volume : Measure (logSpace K))) =
        ∫ p : ℝ × logSpace K, embeddingOfIsRealExp A s a (fun v ↦ p.1 + infinitePlaceMult_6 p.2 v) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ key p)
    rw [hc, logSpaceEqNrComplexPlaces, hvalImpl]
    push_cast
    rw [inv_pow]
    field_simp

end LSeriesContinuation

end DeductionImpl
