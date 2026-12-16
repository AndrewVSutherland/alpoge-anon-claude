module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
import P.ResidueGeometry.FiltrationSystems.SumEqGaussianReal
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.L2FiltrationFlat

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction

theorem sumEqGaussianReal_2 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v)
    (c : ι → ℝ) : μ.map (fun x => ∑ i, c i * x i) =
      gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal := by
  exact valuationInProof.sumEqGaussianReal_2 (X := fun i (x : ι → ℝ) => x i) (fun i => measurable_pi_apply i) h c

theorem measureIdentity_42 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (h : ∀ c : ι → ℝ,
      μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : ι → ℝ := fun i => L (Pi.single i 1)
  have hc : ∀ i, ⇑(L.comp (.single ℝ (fun _ : ι => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [c, mul_comm,
      show (Pi.single i t : ι → ℝ) = t • Pi.single i 1 by ext j; by_cases j = i <;> simp [*]]
  have hL : ⇑L = fun x => ∑ i, c i * x i := funext fun x => by
    rw [← ContinuousLinearMap.sum_comp_single (L := L) (v := x)]
    exact Finset.sum_congr rfl fun i _ => congrFun (hc i) (x i)
  rw [charFunDual_pi]
  simp_rw [charFunDual_eq_charFun_map_one, hc, hL, h, charFun_map_mul, charFun_gaussianReal,
    ← Complex.exp_sum]
  congr 1
  push_cast [Real.coe_toNNReal _ (sq_nonneg _)]
  simp [Finset.sum_div, mul_comm]

variable {L : Type} [CompleteRankLattice L]

theorem SubMatrixLowRelEqCases.valuationToNNRealCoe {y : L2Filtration L} {v : ℝ≥0} (h : y.rankMeasure = gaussianReal 0 v) : SubMatrixLowRelEqCases y := by
  have hvImpl : radius y ^ 2 = v := by rw [L2Filtration.powEqIntegral, h, valuationInProof.gaussianRealEqV]
  rw [SubMatrixLowRelEqCases, h, hvImpl, Real.toNNReal_coe]

theorem SubMatrixLowRelEqCases.subInProof_2 {y : L2Filtration L} (h : SubMatrixLowRelEqCases y) (h0 : y ≠ 0) (a : ℝ) : y.rankMeasure {a} = 0 := by
  have : (radius y ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (pow_pos (dist_pos.2 h0) 2)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) this
  rw [h]; exact measure_singleton a

theorem SubMatrixLowRelEqCases.eNNRealLeMetric {y : L2Filtration L} (h : SubMatrixLowRelEqCases y) : totalRank L = 1 := by
  rw [← L2Filtration.rankMeasure_univ y, h]; simp

theorem SubMatrixLowRelEqCases.spanGtIndicatorIdentity {y : L2Filtration L} (h : SubMatrixLowRelEqCases y) : ResidueGeometry.IntegrableDoubleFactorialCondition y := by
  intro k
  have hm := memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
  rw [ENNReal.coe_natCast] at hm
  rw [h, ← Real.sq_sqrt (sq_nonneg (radius y)), Real.sqrt_sq (valueNonneg y), valuationInProof.gaussianRealIdentity_2,
    integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussianRealEqDoubleFactorial]
  refine ⟨?_, le_of_eq (mul_comm _ _)⟩
  refine (hm.integrable_norm_pow'.const_mul (radius y ^ (2 * k))).congr (.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, (even_two_mul k).pow_abs]

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : MeasurableSpaceMeasureFinCellData Ω L)

private theorem subMembershipEqSpan {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.subMembership (∑ j ∈ s, g j) = ResidueGeometry.boxSum s fun j => C.subMembership (g j) := by
  rw [ResidueGeometry.boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp [C.subMembershipEqZero]
  | cons a l ih => simp [C.subMembershipIdentity, ih]

private theorem isProbabilityMeasureInProof_5 (h : totalRank L = 1) : IsProbabilityMeasure C.ν := by
  have : C.ν.real Set.univ = 1 := by rw [← C.hCellEqReal _ .univ, C.hCellEqTop]; exact h
  exact ⟨by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using this⟩

variable {C} {z : L2Filtration L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (measurableSetReal : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include measurableSetReal hg eg

private theorem subMembershipIdentity_14 : L2Filtration.jointRankMeasure (C.subMembership g) z = μ.map fun q => (g' q.1, q.2) := by
  refine L2Filtration.measureIdentity _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.subMembershipEqCell g hg eg a,    ← measurableSetReal {ω | a ≤ g' ω} b (hg measurableSet_Ici)]
  congr 1

private theorem subMembershipEqAdd (b : ℝ≥0) :
    (b • z ⊞₂ C.subMembership g).rankMeasure = μ.map fun q => g' q.1 + b * q.2 := by
  have h2 : L2Filtration.jointRankMeasure z (C.subMembership g) = μ.map fun q => (q.2, g' q.1) := by
    rw [L2Filtration.measureIdentity_8, subMembershipIdentity_14 measurableSetReal hg eg, Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [L2Filtration.measureIdentity_9, L2Filtration.arithmeticActionLeftMulMatrix, ← L2Filtration.evalIffEqX (C.subMembership g), L2Filtration.measureIdentity_13, h2,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext q; simp [add_comm]

end Cells

section EtaleCoordinates_2
variable {J : Type} [Fintype J] (C : MeasurableSpaceMeasureFinCellData (J → ℝ) L) {x : J → L2Filtration L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.subMembership (f j) = x j)
include hf hx

private theorem subMembershipEqSpan_2 (a : J → ℝ≥0) :
    ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.subMembership g = ResidueGeometry.boxSum Finset.univ fun j => a j • x j := by
  classical
  have key : ∀ s : Finset J, (⇑(∑ j ∈ s, (a j : ℝ) • f j) : (J → ℝ) → ℝ) =ᵐ[C.ν]
      fun q => ∑ j ∈ s, (a j : ℝ) * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 C.ν
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add ((a i : ℝ) • f i) (∑ j ∈ s, (a j : ℝ) • f j),
        Lp.coeFn_smul (a i : ℝ) (f i), hf i, ih] with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  refine ⟨∑ j, (a j : ℝ) • f j, key _, ?_⟩
  rw [subMembershipEqSpan]
  exact ResidueGeometry.spanIdentity fun j _ => by rw [C.subMembershipIdentity_2, hx]

omit [Fintype J] in
private theorem integralEqMatrix (j k : J) : ∫ q, q j * q k ∂C.ν = conePairing (x j) (x k) := by
  rw [← hx j, ← hx k, C.matrixEqInner, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf j, hf k] with q hj hk
  simp [hj, hk, mul_comm]

end EtaleCoordinates_2

theorem sumEqGaussianReal {J : Type} [Fintype J] (C : MeasurableSpaceMeasureFinCellData (J → ℝ) L) {x : J → L2Filtration L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.subMembership (f j) = x j)
    {z : L2Filtration L} (hz : ∀ a, C.MeasurableSetCellCondition (z.step a)) (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0),
      SubMatrixLowRelEqCases (b • z ⊞₂ ResidueGeometry.boxSum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * conePairing (x j) (x k) + 2 * b * ∑ j, c j * conePairing (x j) z +
          b ^ 2 * radius z ^ 2).toNNReal := by
  obtain ⟨μ, _, h1, h2, measurableSetReal, -⟩ := C.realEqCell hz
  have := isProbabilityMeasureInProof_5 C (h 0 0).eNNRealLeMetric
  have : IsProbabilityMeasure μ :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1,
      measure_univ]⟩
  refine ⟨μ, inferInstance, h1, measurableSetReal, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hX : ∀ i, Measurable (X i) := fun i => by cases i <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0,
      μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := subMembershipEqSpan_2 C hf hx (a ∘ some)
    have hn : SubMatrixLowRelEqCases _ := h (a ∘ some) (a none)
    rw [← hl, SubMatrixLowRelEqCases] at hn
    refine ⟨_, Eq.trans ?_ hn⟩
    rw [subMembershipEqAdd measurableSetReal (by fun_prop) eg]
    congr 1; funext q; simp [X, Fintype.sum_option, add_comm]
  have key := valuationInProof.sumEqGaussianReal_2 (μ := μ) hX cone (fun i => i.elim b c)
  have e1 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = conePairing (x j) (x k) := fun j k => by
    rw [← integralEqMatrix C hf hx j k, ← h1, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have e2 : ∀ j, ∫ q, q.1 j * q.2 ∂μ = conePairing (x j) z := fun j => by
    rw [← hx j, L2Filtration.lowIdentity, subMembershipIdentity_14 measurableSetReal (measurable_pi_apply j) (hf j),
      integral_map (by fun_prop) (by fun_prop)]
  have e2' : ∀ j, ∫ q, q.2 * q.1 j ∂μ = conePairing (x j) z := fun j => by
    rw [← e2 j]; congr 1; funext q; ring
  have e3Impl : ∫ q, q.2 * q.2 ∂μ = radius z ^ 2 := by
    rw [L2Filtration.powEqIntegral, ← h2, integral_map measurable_snd.aemeasurable (by fun_prop)]; simp [sq]
  convert key using 2
  · funext q; simp [X, Fintype.sum_option, add_comm]
  · congr 1
    simp only [Fintype.sum_option, X, Option.elim, e1, e2, e2', e3Impl]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
    rw [Finset.sum_mul]

theorem measureIdentity_21 {J : Type} [Fintype J] (C : MeasurableSpaceMeasureFinCellData (J → ℝ) L) {x : J → L2Filtration L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.subMembership (f j) = x j)
    (h : ∀ a : J → ℝ≥0, SubMatrixLowRelEqCases (ResidueGeometry.boxSum Finset.univ fun j => a j • x j))
    (supportIdentity : ∀ j k, j ≠ k → conePairing (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (radius (x j) ^ 2).toNNReal := by
  have := isProbabilityMeasureInProof_5 C (h 0).eNNRealLeMetric
  refine measureIdentity_42 C.ν _ fun c => ?_
  have cone : ∀ a : J → ℝ≥0, ∃ v : ℝ≥0,
      C.ν.map (fun q => ∑ j, (a j : ℝ) * q j) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := subMembershipEqSpan_2 C hf hx a
    have hn : SubMatrixLowRelEqCases _ := h a
    rw [← hl, SubMatrixLowRelEqCases] at hn
    exact ⟨_, (Measure.map_congr eg).symm.trans ((C.subMembershipIdentity_6 g).symm.trans hn)⟩
  rw [sumEqGaussianReal_2 C.ν cone c]
  congr 1
  simp only [integralEqMatrix C hf hx]
  rw [Finset.sum_congr rfl fun j _ =>
    Finset.sum_eq_single j (fun k _ hk => by rw [supportIdentity j k (Ne.symm hk), mul_zero]) (by simp)]
  rw [Real.toNNReal_sum_of_nonneg fun j _ => by
    rw [matrixEqPow]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrixEqPow, ← Real.toNNReal_mul (sq_nonneg _)]
  ring_nf

theorem commConstSmul {V V' z : L2Filtration L} (o : L2Filtration.IsOpposite V V') (k : L2Filtration.PairingsCancelOnSteps V V' z)
    (h : ∀ a b : ℝ≥0, SubMatrixLowRelEqCases (a • z ⊞₂ b • V)) (c : ℝ≥0) : SubMatrixLowRelEqCases (z ⊞₂ c • V') := by
  have comm : L2Filtration.TopComapBoundConstData (fun _ : Unit => V) (fun _ => V') :=
    ⟨fun _ => o, fun _ _ => ⟨o.constSmul, o.constSmulConst⟩⟩
  obtain ⟨C, hc, edgeInProof_6⟩ := comm.cellIff
  obtain ⟨f, hf, hfVImpl, hHgVIdentity⟩ := L2Filtration.univLeAdd C hc ()
  obtain ⟨μ, hμ, -, measurableSetReal, hPowEqMatrix⟩ := sumEqGaussianReal C (x := fun _ => V) (f := fun _ => f) (fun _ => hf)
    (fun _ => hfVImpl) (z := z) (fun a => edgeInProof_6 _ fun _ => k a)
    (fun a b => by simpa [Finset.univ_unique, ResidueGeometry.spanIdentity_8] using h b (a ()))
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => c * -q () := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hf] with q h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.neg_apply, h3, smul_eq_mul]
  have hl : C.subMembership ((c : ℝ) • -f) = c • V' := by rw [C.subMembershipIdentity_2, hHgVIdentity]
  have hz1Impl : (1 : ℝ≥0) • z = z := by rw [L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.evalIffEqX]
  have e : (z ⊞₂ c • V').rankMeasure = μ.map fun q => ∑ j : Unit, -(c : ℝ) * q.1 j + (1 : ℝ) * q.2 := by
    rw [← hz1Impl, ← hl, subMembershipEqAdd measurableSetReal (by fun_prop) eg 1]
    congr 1; funext q; simp
  exact SubMatrixLowRelEqCases.valuationToNNRealCoe (e.trans (hPowEqMatrix _ 1))

end ArithmeticProofFramework.PrimePowerModules
