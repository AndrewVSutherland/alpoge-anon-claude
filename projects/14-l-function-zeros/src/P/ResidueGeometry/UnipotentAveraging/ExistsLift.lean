module

public import P.ResidueGeometry.UnipotentAveraging.ExpectLeExpectMulExpect

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
open RadialMetricAction Finset

theorem integralLeToReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞)
    (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) : ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf)]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hg ?_)
  exact (lintegral_mono fun t => h t).trans (setLIntegral_le_lintegral _ _)

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM)

theorem evalIdentityIdentity_27 (s : K) (ξ : L2Filtration L.S) : (L.evalIdentity_14 s ξ).firstMoment = ξ.firstMoment := L2Filtration.measurableSndEq _ _ _ ξ

theorem exists_liftImpl {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : L2Filtration L.S, (∀ s, L.evalIdentity_14 s H = (expMemC hM hc U).fiber (s, 1)) ∧
      L.stepSub_2 H ≤ ENNReal.ofReal (expMemC hM hc U).ringHomEqSupport ∧
      ∀ (ξ : L2Filtration L.S) (R : ℝ), 0 ≤ R → StepCondition ξ R → L.stepSub_2 ξ ≠ ∞ →
        ∑ v, conePairing (L2Filtration.ofLatticeElement (U v)) (L.evalIdentity_14 (c v) ξ) - (L.stepSub_2 ξ).toReal ≤ conePairing ξ H := by
  obtain ⟨H, logHeightLeFinrank, torsionPoints, hip⟩ := L.hn (dataInProof_2 c hc U)
  have ev : ∀ s, L.evalIdentity_14 s H = (expMemC hM hc U).fiber (s, 1) := fun s => L2Filtration.ext (funext (logHeightLeFinrank s))
  refine ⟨H, ev, torsionPoints, fun ξ R hR hξ fin => ?_⟩
  have matrixLst : ∀ v, conePairing (L2Filtration.ofLatticeElement (U v)) (L.evalIdentity_14 (c v) ξ) = -R * val (U v) +
      ∫ a in -R..R, conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 (c v) ξ).step a)) (L2Filtration.ofLatticeElement (U v)) := fun v => by
    have hr := (L.stepConditionIff (c v)).2 hξ
    rw [matrixIdentity, L2Filtration.matrixIdentity_60 hR hr.1 hr.2, L2Filtration.matrixIdentityEq]
  have i₁ : ∀ v, IntervalIntegrable (fun a => conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 (c v) ξ).step a)) (L2Filtration.ofLatticeElement (U v)))
      volume (-R) R := fun v => L2Filtration.intervalIntegrableGtMatrix _ _ _ _
  have i₂ : IntervalIntegrable (fun a => ∑ v, conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 (c v) ξ).step a)) (L2Filtration.ofLatticeElement (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => i₁ v).congr fun a _ => by simp
  have i₃ := L2Filtration.intervalIntegrableGtMatrix ξ H (-R) R
  have key := integralLeToReal (by linarith : -R ≤ R) (g := fun a => L.dg (ξ.step a))
    (f := fun a => ∑ v, conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 (c v) ξ).step a)) (L2Filtration.ofLatticeElement (U v)) -
      conePairing (L2Filtration.ofLatticeElement (ξ.step a)) H) (i₂.sub i₃) fin fun a => by
    by_cases hx : L.dg (ξ.step a) = ∞
    · simp [hx]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hip U c (fun _ => rfl) (fun _ => rfl) (ξ.step a) hx
    simp only [L2Filtration.matrixIdentity_29, inf_comm] at this ⊢
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub i₂ i₃,
    intervalIntegral.integral_finsetSum fun v _ => i₁ v] at key
  change _ ≤ (L.stepSub_2 ξ).toReal at key
  rw [L2Filtration.matrixIdentity_60 hR hξ.1 hξ.2, ← evalIdentityIdentity_27 L 0, ev, sumIdentity_76]
  simp only [matrixLst, sum_add_distrib, ← mul_sum]
  exact sub_le_iff_le_add'.2 (by linarith [key])

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ}
  {z : ι → M.F} {ξ : L2Filtration L.S}

def matrixLab (L : SubBoundedLatticeHomData M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : L2Filtration L.S)
    (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.firstMoment + ϑ * (∑ v, conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (L.evalIdentity_14 (ν (σ v)) ξ) - (L.stepSub_2 ξ).toReal)

theorem matrixLabIdentity (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) (ξ : L2Filtration L.S) :
    (𝔼 σ : Fin (2 * r) → ι, matrixLab L ν ϑ r z ξ σ) = L.matrixEvalIdentity ν ϑ z ξ := by
  have cellInProof : ∀ i, conePairing (z i) (L.evalIdentity_14 (ν i) ξ) = -(r * ϑ) * ξ.firstMoment +
      ϑ * ∑ v, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (L.evalIdentity_14 (ν i) ξ) := fun i => by
    rw [stepIdentity_18 hValuePos_4 (hz i), evalIdentityIdentity_27]; rfl
  have node : ∀ v : Fin (2 * r), (𝔼 σ : Fin (2 * r) → ι, conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v))
      (L.evalIdentity_14 (ν (σ v)) ξ)) = 𝔼 i, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (L.evalIdentity_14 (ν i) ξ) :=
    fun v => updateIdentityEq (fun i => conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (L.evalIdentity_14 (ν i) ξ)) v
  simp only [matrixLab, SubBoundedLatticeHomData.matrixEvalIdentity, cellInProof, mul_sub, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, Fintype.expect_const, expect_sum_comm, node]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem matrixLabLePow (hξ : StepCondition ξ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    matrixLab L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have hn : radius ξ ≤ r * ϑ := rBound_6 L.hOneIdentity_3 (by positivity) hξ
  have h₁ := (abs_le.1 ((rBound_5 L.hOneIdentity_3 ξ).trans hn)).1
  have h₂ : ∑ v, conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (L.evalIdentity_14 (ν (σ v)) ξ) ≤ 2 * r * (r * ϑ) := by
    refine (Finset.sum_le_sum fun v _ => (le_abs_self _).trans ((mulLeOfLeOneLeftOneBoundLe hm _ _).trans
      ((L.evalIdentityIdentity_11 _ ξ).le.trans hn))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h₃ := mul_le_mul_of_nonneg_left (by linarith [(L.stepSub_2 ξ).toReal_nonneg] :
    _ - (L.stepSub_2 ξ).toReal ≤ 2 * r * (r * ϑ)) ϑ.coe_nonneg
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ r * ϑ)
  have h₅ : -(r * ϑ) * ξ.firstMoment ≤ ((r : ℝ) * ϑ) ^ 2 := by nlinarith [h₄]
  have h₆ : (ϑ : ℝ) * (2 * r * (r * ϑ)) = 2 * ((r : ℝ) * ϑ) ^ 2 := by ring
  rw [matrixLab]
  linarith

theorem rangeCoeNonneg (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, StepCondition (z i) (r * ϑ)) (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) : StepCondition ξ (r * ϑ) := by
  have hNNRealIdentity_4 : (0 : ℝ) < ϑ := hValuePos_4
  obtain ⟨ζ, hζ, hr⟩ := L.existsMatrixIsUnit hν hNNRealIdentity_4 (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hπ hNNRealIdentity_4.le]) z hz
  have := hξ.evalBoundInProof hζ
  simp only [dist_self, expect_const_zero] at this
  rwa [dist_le_zero.1 this]

theorem distLeMatrixLab (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (range : StepCondition ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : L2Filtration L.S, (∀ s, L.evalIdentity_14 s Ξ = injectiveData hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ integralIdentityCoeffIdentity hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := by
  obtain ⟨H, logHeightLeFinrank, torsionPoints, hip⟩ := exists_liftImpl L h (lab ϑ r z σ)
  have ev : ∀ s, L.evalIdentity_14 s ((ϑ • H).shift (-(r * ϑ))) = injectiveData hM ν ϑ r z σ s := fun s => by
    rw [SubBoundedLatticeHomData.evalIdentityIdentity_21, SubBoundedLatticeHomData.evalIdentityIdentity_8, logHeightLeFinrank, injectiveDataEqLab hM h]
  refine ⟨_, ev, ?_⟩
  have hH : L.stepSub_2 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top torsionPoints
  have A := hξ.finrankBound_22 (ζ := (ϑ • H).shift (-(r * ϑ))) (by
    rw [SubBoundedLatticeHomData.natAbsIdentity_16, SubBoundedLatticeHomData.mulIdentity_109]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hH)
  have lift := mul_le_mul_of_nonneg_left (hip ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have deg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (valueNonneg_59 _) torsionPoints)
    (sq_nonneg (ϑ : ℝ))
  simp only [SubBoundedLatticeHomData.matrixEvalIdentity, ev, SubBoundedLatticeHomData.natAbsIdentity_16, SubBoundedLatticeHomData.mulIdentity_109, ENNReal.toReal_mul,
    ENNReal.coe_toReal, L2Filtration.matrixIdentity_33, matrixIdentity_4] at A
  rw [integrableOnEqIoi, L2Filtration.matrixIdentity_33, matrixIdentity_4, ← L.evalIdentityIdentity_11 0, ev, integralIdentityCoeffIdentity, matrixLab,
    injectiveDataEqLab_2 hM h, matrixIdentity H]
  rw [matrixIdentity H] at A
  simp only [Function.comp] at lift
  nlinarith

theorem distLeErr_2 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (injectiveData hM ν ϑ r z σ s) (L.evalIdentity_14 s ξ) ^ 2 ≤ err σ := by
  have range := rangeCoeNonneg hValuePos_4 hν hπ (fun i => (hz i).2) hξ
  refine ⟨fun σ => integralIdentityCoeffIdentity hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * supportLeLog ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · obtain ⟨Ξ, -, hd⟩ := distLeMatrixLab hξ range h
      simp only [supportLeLog, h, ite_true, mul_zero, add_zero]
      exact (sq_nonneg _).trans hd
    · simp only [supportLeLog, h, ite_false, mul_one, valueEqZero_227 hM h]
      nlinarith [matrixLabLePow (ν := ν) (z := z) range σ, sq_nonneg (radius ξ)]
  · have e := mul_le_mul_of_nonneg_left (powBoundInProof_139 (r := r) hν)
      (by positivity : (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2)
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
      matrixLabIdentity hValuePos_4 hz, hξ.powIdentity_53]
    nlinarith [powBoundInProof_164 hM hValuePos_4 hν hz]
  · obtain ⟨Ξ, logHeightLeFinrank, hd⟩ := distLeMatrixLab hξ range h
    rw [← logHeightLeFinrank s]
    refine (pow_le_pow_left₀ dist_nonneg (L.distBound_40 s Ξ ξ) 2).trans (hd.trans_eq ?_)
    simp [supportLeLog, h]

end ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
