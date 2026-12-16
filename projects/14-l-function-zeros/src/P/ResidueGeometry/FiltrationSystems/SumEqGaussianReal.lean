module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Measure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.DoubleFactorialLePow
@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.valuationInProof

theorem gaussianRealEqV (v : ℝ≥0) : ∫ t, t ^ 2 ∂gaussianReal 0 v = v := by
  have e := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal] at e
  simpa using e
theorem gaussianRealIdentity_2 (σ : ℝ) :
    gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [sq_nonneg]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
section One
variable {X : Ω → ℝ} {v : ℝ≥0} (hX : Measurable X) (h : μ.map X = gaussianReal 0 v)
include hX h
theorem memLpInProof_2 : MemLp X 2 μ := by
  have e := memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top
  rw [← h, memLp_map_measure_iff (by fun_prop) hX.aemeasurable] at e
  exact e
theorem integrableEqIoi : ∫ ω, X ω ^ 2 ∂μ = v := by
  rw [← gaussianRealEqV, ← h, integral_map hX.aemeasurable (by fun_prop)]
theorem integrableGtExp_2 (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
  have e := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  rw [← h, integrable_map_measure (by fun_prop) hX.aemeasurable] at e
  exact e
theorem expIdentity_75 : ∫ ω, Real.exp (X ω) ∂μ = Real.exp ((∫ ω, X ω ^ 2 ∂μ) / 2) := by
  have e := integral_map (μ := μ) hX.aemeasurable (f := Real.exp) (by fun_prop)
  rw [h] at e
  rw [valuationInProof.integrableEqIoi hX h, ← e]
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
end One
theorem sumIdentity_430 {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h : ∀ i, MemLp (X i) 2 μ)
    (c : ι → ℝ) :
    ∫ ω, (∑ i, c i * X i ω) ^ 2 ∂μ = ∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ := by
  have int : ∀ i k, Integrable (fun ω => c i * X i ω * (c k * X k ω)) μ :=
    fun i k => ((h i).const_mul (c i)).integrable_mul ((h k).const_mul (c k))
  simp_rw [sq, Finset.sum_mul_sum, ← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => int i k).trans ?_
  exact Finset.sum_congr rfl fun k _ => by congr 1; funext ω; ring

theorem addEqGaussianReal (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (h : ∀ a b : ℝ≥0, ∃ v : ℝ≥0, ν.map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v)
    (s t : ℝ) :
    ∃ v : ℝ≥0, ν.map (fun p => s * p.1 + t * p.2) = gaussianReal 0 v := by
  have measurableGtENNReal : ∀ a b : ℝ, Measurable fun p : ℝ × ℝ => a * p.1 + b * p.2 := fun a b => by fun_prop
  have law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ v : ℝ≥0, ν.map (fun p => a * p.1 + b * p.2) = gaussianReal 0 v := fun a b ha hb => by
    simpa [ha, hb] using h a.toNNReal b.toNNReal
  have all : IntegrableExpCondition ν := monoFunProp
    (fun τ => (law 1 0 zero_le_one le_rfl).elim fun _ hvImpl => by
      simpa using valuationInProof.integrableGtExp_2 (measurableGtENNReal 1 0) hvImpl τ)
    (fun τ => (law 0 1 le_rfl zero_le_one).elim fun _ hvImpl => by
      simpa using valuationInProof.integrableGtExp_2 (measurableGtENNReal 0 1) hvImpl τ)
  have mem : ∀ i : Fin 2, MemLp (![Prod.fst, Prod.snd] i : ℝ × ℝ → ℝ) 2 ν := by
    intro i
    fin_cases i
    · simpa using (law 1 0 zero_le_one le_rfl).elim fun _ hvImpl => valuationInProof.memLpInProof_2 (measurableGtENNReal 1 0) hvImpl
    · simpa using (law 0 1 le_rfl zero_le_one).elim fun _ hvImpl => valuationInProof.memLpInProof_2 (measurableGtENNReal 0 1) hvImpl
  have distBound_4 : ∀ a b : ℝ, ∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν = a * a * ∫ p, p.1 * p.1 ∂ν
      + a * b * ∫ p, p.1 * p.2 ∂ν + (b * a * ∫ p, p.2 * p.1 ∂ν + b * b * ∫ p, p.2 * p.2 ∂ν) :=
    fun a b => by simpa [Fin.sum_univ_two] using sumIdentity_430 mem ![a, b]
  have univInProof_12 : ∀ a > 0, ∀ b > 0,
      expInProof_35 ν a b = Real.exp ((∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν) / 2) := fun a ha b hb =>
    (law a b ha.le hb.le).elim fun _ hvImpl => valuationInProof.expIdentity_75 (measurableGtENNReal a b) hvImpl
  have rothCondition_3 : ∀ a b, expInProof_35 ν a b = Real.exp ((∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν) / 2) := by
    intro a b
    have isOpenMemTarget : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
      (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually
        (lt_mem_nhds (by simp))
    have eq := (all.analyticOnNhdGtExp (a - 1) (b - 1)).eq_of_eventuallyEq
      (fun τ _ => by simp only [distBound_4]; fun_prop) (z₀ := 0)
      (((isOpenMemTarget (a - 1)).and (isOpenMemTarget (b - 1))).mono fun τ hτ => univInProof_12 _ hτ.1 _ hτ.2)
    simpa using congrFun eq 1
  refine ⟨(∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν).toNNReal, ?_⟩
  have e := allIntegrableExpSetEq (μ' := gaussianReal 0 (∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν).toNNReal)
    (measurableGtENNReal s t) measurable_id (fun τ => by simpa only [mul_add, mul_assoc] using all (τ * s) (τ * t))
    (funext fun τ => ?_)
  · rwa [Measure.map_id] at e
  have ev := rothCondition_3 (τ * s) (τ * t)
  simp only [expInProof_35, distBound_4] at ev
  rw [mgf_id_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun p => sq_nonneg _), distBound_4]
  simp only [mgf, mul_add, ← mul_assoc, ev]
  congr 1
  ring

variable [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
  (hX : ∀ i, Measurable (X i))
  (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, (a i : ℝ) * X i ω) = gaussianReal 0 v)
include hX h
theorem comapEqMvPolynomial (c : ι → ℝ) :
    ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, c i * X i ω) = gaussianReal 0 v := by
  let P : Ω → ℝ × ℝ := fun ω =>
    (∑ i, ((c i).toNNReal : ℝ) * X i ω, ∑ i, ((-c i).toNNReal : ℝ) * X i ω)
  have endInProof_4 : Measurable P := by fun_prop
  have cone : ∀ a b : ℝ≥0, ∃ v : ℝ≥0,
      (μ.map P).map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v := fun a b => by
    obtain ⟨v, hvImpl⟩ := h fun i => a * (c i).toNNReal + b * (-c i).toNNReal
    refine ⟨v, ?_⟩
    rw [Measure.map_map (by fun_prop) endInProof_4, ← hvImpl]
    congr 1; funext ω
    simp only [Function.comp_apply, P, NNReal.coe_add, NNReal.coe_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  obtain ⟨v, hvImpl⟩ := addEqGaussianReal (μ.map P) cone 1 (-1)
  refine ⟨v, ?_⟩
  rw [← hvImpl, Measure.map_map (by fun_prop) endInProof_4]
  congr 1; funext ω
  simp only [Function.comp_apply, P, one_mul, neg_one_mul, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib, ← sub_mul, Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
theorem sumEqGaussianReal_2 (c : ι → ℝ) : μ.map (fun ω => ∑ i, c i * X i ω) =
    gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ).toNNReal := by
  classical
  have mem : ∀ i, MemLp (X i) 2 μ := fun i => by
    obtain ⟨w, hw⟩ := comapEqMvPolynomial hX h (Pi.single i 1)
    simpa [Pi.single_apply] using valuationInProof.memLpInProof_2 (by fun_prop) hw
  obtain ⟨v, hvImpl⟩ := comapEqMvPolynomial hX h c
  rw [hvImpl, ← sumIdentity_430 mem, valuationInProof.integrableEqIoi (by fun_prop) hvImpl, Real.toNNReal_coe]
end ArithmeticProofFramework.PrimePowerModules.valuationInProof
