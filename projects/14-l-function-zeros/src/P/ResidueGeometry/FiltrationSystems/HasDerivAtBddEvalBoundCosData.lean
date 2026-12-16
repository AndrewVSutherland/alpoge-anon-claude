module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsFiniteMeasureIntegrableMapMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework

structure MeasurableBddCosData (F : ℝ → ℝ) : Prop where
  measurableGtENNReal : Measurable F
  bdd : ∃ B, ∀ x, |F x| ≤ B

structure HasDerivAtBddEvalBoundCosData (f f' : ℝ → ℝ) (L : ℝ) : Prop where
  aevalEqPolynomial : ∀ x, HasDerivAt f (f' x) x
  bdd : MeasurableBddCosData f
  cosInProof : MeasurableBddCosData f'
  evalBoundInProof : ∀ x y, |f' x - f' y| ≤ L * |x - y|

section Test
variable {f f' F : ℝ → ℝ} {L : ℝ}

theorem MeasurableBddCosData.evalIff (h : MeasurableBddCosData F) (a u : ℝ) : MeasurableBddCosData fun x => a * F (u * x) := by
  obtain ⟨B, hB⟩ := h.bdd
  refine ⟨measurable_const.mul (h.measurableGtENNReal.comp (measurable_id'.const_mul u)), |a| * B, fun x => ?_⟩
  rw [abs_mul]
  gcongr
  exact hB _

theorem MeasurableBddCosData.integrableGtGaussianReal {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (h : MeasurableBddCosData F)
    {X V : Ω → ℝ} (hX : Integrable X ν) (hV : Measurable V) :
    Integrable (fun ω => X ω * F (V ω)) ν := by
  obtain ⟨B, hB⟩ := h.bdd
  exact hX.mul_bdd (h.measurableGtENNReal.comp hV).aestronglyMeasurable
    (.of_forall fun ω => by simpa using hB (V ω))

theorem MeasurableBddCosData.integrableInProof {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (h : MeasurableBddCosData F) {V : Ω → ℝ} (hV : Measurable V) : Integrable (fun ω => F (V ω)) ν := by
  simpa using h.integrableGtGaussianReal (integrable_const (1 : ℝ)) hV

theorem HasDerivAtBddEvalBoundCosData.valueNonneg_3 (h : HasDerivAtBddEvalBoundCosData f f' L) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.evalBoundInProof 1 0)

theorem HasDerivAtBddEvalBoundCosData.evalIff (h : HasDerivAtBddEvalBoundCosData f f' L) (u : ℝ) :
    HasDerivAtBddEvalBoundCosData (fun x => f (u * x)) (fun x => u * f' (u * x)) (u ^ 2 * L) := by
  refine ⟨fun x => ?_, by simpa using h.bdd.evalIff 1 u, h.cosInProof.evalIff u u, fun x y => ?_⟩
  · simpa [Function.comp_def, mul_comm] using
      (h.aevalEqPolynomial (u * x)).comp x ((hasDerivAt_id' x).const_mul u)
  · rw [← mul_sub, abs_mul]
    calc _ ≤ |u| * (L * |u * x - u * y|) := by gcongr; exact h.evalBoundInProof _ _
      _ = _ := by rw [← mul_sub, abs_mul, ← sq_abs u]; ring

theorem sinCos : HasDerivAtBddEvalBoundCosData Real.sin Real.cos 1 :=
  ⟨Real.hasDerivAt_sin, ⟨Real.continuous_sin.measurable, 1, Real.abs_sin_le_one⟩,
    ⟨Real.continuous_cos.measurable, 1, Real.abs_cos_le_one⟩,
    fun x y => by rw [one_mul]; exact Real.abs_cos_sub_cos_le x y⟩

theorem cosGtSin : HasDerivAtBddEvalBoundCosData Real.cos (fun x => -Real.sin x) 1 :=
  ⟨Real.hasDerivAt_cos, ⟨Real.continuous_cos.measurable, 1, Real.abs_cos_le_one⟩,
    ⟨Real.continuous_sin.neg.measurable, 1, fun x => by rw [abs_neg]; exact Real.abs_sin_le_one x⟩,
    fun x y => by rw [one_mul, neg_sub_neg, abs_sub_comm]; exact Real.abs_sin_sub_sin_le x y⟩

theorem HasDerivAtBddEvalBoundCosData.aevalIdentity_10 (h : HasDerivAtBddEvalBoundCosData f f' L) (v x : ℝ) :
    |f (v + x) - f v - x * f' v| ≤ L * x ^ 2 := by
  have hL := h.valueNonneg_3
  have hd : ∀ t, HasDerivAt (fun t => f (v + t) - t * f' v) (f' (v + t) - f' v) t := fun t => by
    convert ((h.aevalEqPolynomial (v + t)).comp t ((hasDerivAt_id' t).const_add v)).sub
      ((hasDerivAt_id' t).mul_const (f' v)) using 1 <;> first | rfl | simp
  have hb : ∀ t ∈ uIcc 0 x, ‖f' (v + t) - f' v‖ ≤ L * |x| := fun t ht => by
    calc _ ≤ L * |v + t - v| := h.evalBoundInProof _ _
      _ ≤ L * |x| := by gcongr L * ?_; simpa using abs_sub_left_of_mem_uIcc ht
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hb (convex_uIcc 0 x) left_mem_uIcc right_mem_uIcc
  simpa [sub_right_comm, sq, mul_assoc] using key
end Test

section Sum
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {f f' : ℝ → ℝ} {L : ℝ}

theorem HasDerivAtBddEvalBoundCosData.depBound_2 (h : HasDerivAtBddEvalBoundCosData f f' L) {X V : Ω → ℝ} (hX : MeasureMeasurableIntIsFiniteData ν X) (hV : Measurable V)
    {c : ℝ} (hc : 0 ≤ c) (comapSubmodule_5 : ∫ ω, X ω * f (V ω) ∂ν = 0)
    (var : ∫ ω, X ω ^ 2 * f' (V ω) ∂ν = c * ∫ ω, f' (V ω) ∂ν) :
    |∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν| ≤
      L * (∫ ω, |X ω| ^ 3 ∂ν + c * ∫ ω, |X ω| ∂ν) := by
  have hEqInProof_39 : Measurable fun ω => V ω + X ω := hV.add hX.measurableGtENNReal
  have i1Impl := h.bdd.integrableGtGaussianReal hX.integrableInProof hEqInProof_39
  have i2Impl := h.bdd.integrableGtGaussianReal hX.integrableInProof hV
  have e1 : ∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν =
      ∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * f' (V ω)) ∂ν -
        c * ∫ ω, (f' (V ω + X ω) - f' (V ω)) ∂ν := by
    simp_rw [mul_sub, ← mul_assoc, ← sq]
    rw [integral_sub ?_ (h.cosInProof.integrableGtGaussianReal (hX.pow 2).integrableInProof hV), integral_sub i1Impl i2Impl,
      integral_sub (h.cosInProof.integrableInProof hEqInProof_39) (h.cosInProof.integrableInProof hV), comapSubmodule_5, var]
    · ring
    · exact i1Impl.sub i2Impl
  have b1Impl : |∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * f' (V ω)) ∂ν| ≤
      L * ∫ ω, |X ω| ^ 3 ∂ν := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hX.int 3).const_mul L) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, pow_succ', sq_abs, mul_left_comm]
    gcongr
    exact h.aevalIdentity_10 _ _
  have b2Impl : |∫ ω, (f' (V ω + X ω) - f' (V ω)) ∂ν| ≤ L * ∫ ω, |X ω| ∂ν := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (by simpa using (hX.int 1).const_mul L)
      (.of_forall fun ω => ?_)
    simpa using h.evalBoundInProof (V ω + X ω) (V ω)
  rw [e1, abs_le] at *
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left b2Impl.1 hc, mul_le_mul_of_nonneg_left b2Impl.2 hc]

theorem HasDerivAtBddEvalBoundCosData.infinitePlaceLeLogHeight (h : HasDerivAtBddEvalBoundCosData f f' L) {J : Type*} [Fintype J] {X : J → Ω → ℝ}
    (hX : ∀ j, MeasureMeasurableIntIsFiniteData ν (X j)) {c : J → ℝ} (hc : ∀ j, 0 ≤ c j)
    (comapSubmodule_5 : ∀ j, ∫ ω, X j ω * f (∑ i, X i ω - X j ω) ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * f' (∑ i, X i ω - X j ω) ∂ν =
      c j * ∫ ω, f' (∑ i, X i ω - X j ω) ∂ν) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, c j) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ ω, |X j ω| ^ 3 ∂ν + c j * ∫ ω, |X j ω| ∂ν) := by
  have hS : Measurable fun ω => ∑ i, X i ω := Finset.measurable_sum _ fun i _ => (hX i).measurableGtENNReal
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => h.bdd.integrableGtGaussianReal (hX j).integrableInProof hS,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hVjImpl : Measurable fun ω => ∑ i, X i ω - X j ω := hS.sub (hX j).measurableGtENNReal
  simpa only [sub_add_cancel] using h.depBound_2 (hX j) hVjImpl (hc j) (comapSubmodule_5 j) (var j)
end Sum

section Char
open Complex
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem expEqCos {g : ℝ → ℝ} (hg : Integrable g μ) (s : ℝ) :
    ∫ x, g x * exp (s * x * I) ∂μ =
      (∫ x, g x * Real.cos (s * x) ∂μ : ℝ) + (∫ x, g x * Real.sin (s * x) ∂μ : ℝ) * I := by
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add ?_ ?_]
  · congr 1 with x
    push_cast
    rw [exp_mul_I]
    ring
  · exact (sinCos.cosInProof.integrableGtGaussianReal hg (measurable_id'.const_mul s)).ofReal
  · exact (sinCos.bdd.integrableGtGaussianReal hg (measurable_id'.const_mul s)).ofReal.mul_const I

private theorem hasDerivAtCharFun (int : Integrable id μ)
    (hIntegralIdentity_3 : ∀ f f' L, HasDerivAtBddEvalBoundCosData f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) (s : ℝ) :
    HasDerivAt (charFun μ) (-(c * s) * charFun μ s) s := by
  have hnorm : ∀ t x : ℝ, ‖exp (t * x * I)‖ = 1 := fun t x => by
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s)
    (F := fun t x : ℝ => exp (t * x * I)) (F' := fun t x : ℝ => exp (t * x * I) * (1 * x * I))
    (bound := fun x => |x|) Filter.univ_mem (.of_forall fun t => by fun_prop)
    (.of_bound (by fun_prop) 1 (.of_forall fun x => (hnorm s x).le)) (by fun_prop)
    (.of_forall fun x t _ => by simp [hnorm]) int.abs (.of_forall fun x t _ =>
      (((hasDerivAt_id' (t : ℂ)).mul_const (x : ℂ)).mul_const I).cexp.comp_ofReal)).2
  simp only [← charFun_apply_real] at hd
  refine hd.congr_deriv ?_
  have sinInProof_5 := hIntegralIdentity_3 _ _ _ (sinCos.evalIff s)
  have hcos := hIntegralIdentity_3 _ _ _ (cosGtSin.evalIff s)
  simp only [mul_neg, integral_neg, integral_const_mul] at sinInProof_5 hcos
  simp_rw [one_mul, ← mul_assoc, integral_mul_const, mul_comm (exp _)]
  have h0 := expEqCos (μ := μ) int s
  have h1 := expEqCos (μ := μ) (integrable_const (1 : ℝ)) s
  simp only [id, ofReal_one, one_mul] at h0 h1
  rw [h0, charFun_apply_real, h1, sinInProof_5, hcos]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem gaussianRealIdentity_6 (int : Integrable id μ)
    (hIntegralIdentity_3 : ∀ f f' L, HasDerivAtBddEvalBoundCosData f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) :
    μ = gaussianReal 0 c := by
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [charFun_gaussianReal]
  have hψ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => charFun μ t * exp (((c : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))
      0 t := fun t => by
    convert (hasDerivAtCharFun int hIntegralIdentity_3 t).mul
      (((hasDerivAt_pow 2 (t : ℂ)).const_mul ((c : ℝ) : ℂ)).div_const 2).cexp.comp_ofReal using 1
    push_cast
    ring
  have hk := is_const_of_deriv_eq_zero (fun t => (hψ t).differentiableAt) (fun t => (hψ t).deriv)
    s 0
  simp at hk
  rw [eq_inv_of_mul_eq_one_left hk, ← exp_neg]
  congr 1
  push_cast
  ring
end Char

end ArithmeticProofFramework
