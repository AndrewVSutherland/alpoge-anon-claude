module

public import P.ResidueGeometry.UnipotentAveraging.InjectiveData
import P.ResidueGeometry.UnipotentAveraging.ExistsLift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ExpectSumCommExpectConstTheory
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem injectiveDataNonneg (σ) : 0 ≤ injectiveData_2 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injectiveDataEqLab_2 hM h]; exact mul_nonneg (sq_nonneg _) (valueNonneg_59 _)
  · rw [injectiveDataEqZero hM h]
omit [Nonempty ι] in
theorem stepConditionInjectiveData (σ s) : StepCondition (injectiveData hM ν ϑ r z σ s) (r * ϑ) := stepConditionInjectiveData_2 hM σ s
omit [Nonempty ι] in
theorem injectiveDataIdentity_2 (σ s s') : radius (injectiveData hM ν ϑ r z σ s) = radius (injectiveData hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · refine (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 ?_
    rw [injectiveDataIdentity_3 hM h, injectiveDataIdentity_3 hM h, injectiveDataEqLab_3 hM h, injectiveDataEqLab_3 hM h, powIdentity_118,
      powIdentity_118]
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h]
omit [Nonempty ι] in
theorem matrixBound_38 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ u : M.F) (h₀ : StepStepConditionCondition z₀ ϑ (r * ϑ))
    (hu : ∀ i a, conePairing (L2Filtration.ofLatticeElement ((z i).step a)) u = conePairing (L2Filtration.ofLatticeElement (z₀.step a)) u) (s : K) :
    conePairing z₀ u ≤ conePairing (injectiveData hM ν ϑ r z σ s) u := by
  have key : ∑ v : Fin (2 * r), conePairing (L2Filtration.ofLatticeElement (z₀.step (((v : ℕ) + 1 - r) * ϑ))) u ≤
      conePairing ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) u :=
    (Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm).trans_le
      (BinaryForms.aIdentity (dataInProof_2 (ν ∘ σ) h (lab ϑ r z σ)) (s, 1) (valueNeZero_4 s) u)
  have := mul_le_mul_of_nonneg_left key ϑ.coe_nonneg
  rw [stepIdentity_18 hValuePos_4 h₀ u, matrixIdentity _ u, matrixIdentity_280 hM h, matrixIdentity u]
  exact (add_le_add_iff_left _).2 this
omit [Nonempty ι] in
theorem injectiveDataIdentity (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ : M.F) (h₀ : StepStepConditionCondition z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a))
    (s : K) : (injectiveData hM ν ϑ r z σ s).firstMoment = z₀.firstMoment := by
  have wittVector_6 : val (⊤ : M.Sub Unit) = 1 := hM
  have e := stepIdentity_18 hValuePos_4 h₀ (L2Filtration.ofLatticeElement ⊤)
  simp only [L2Filtration.matrixIdentity_29, inf_top_eq, L2Filtration.matrixIdentityEq, wittVector_6] at e
  rw [matrixIdentity, L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul] at e
  rw [injectiveDataEqLab_3 hM h, e, mul_one]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun v _ => hu (σ v) _))
private theorem uniformBoundsLeCard {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have := Nat.cast_nonneg (α := ℝ) r
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (pow_nonneg this 4) hπ₀))
    (sq_nonneg (ϑ : ℝ)), mul_nonneg (mul_nonneg this (sub_nonneg.2 hπ)) (sq_nonneg (ϑ : ℝ))]
private theorem finrankLeMult {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π)
    (hπ : 80 * r ^ 3 * π ≤ 1) : 80 * r ^ m * π ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hm₀]
  · have : (r : ℝ) ^ m ≤ r ^ 3 := pow_le_pow_right₀ (by exact_mod_cast hr) hm
    nlinarith
private theorem cardBound_9 (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) : 2 * r * π ≤ 1 := by
  have := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  rw [pow_one] at this
  nlinarith [mul_nonneg (Nat.cast_nonneg r) hπ₀]
theorem injectiveDataLePow (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (radius (injectiveData hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, conePairing (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (powBoundInProof_164 hM hValuePos_4 hν hz).trans (uniformBoundsLeCard (by norm_num) (cardBoundNonneg hν) hπ)
theorem distLeErr (L : SubBoundedLatticeHomData M hM) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) {ξ : L2Filtration L.S} (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (injectiveData hM ν ϑ r z σ s) (L.evalIdentity_14 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := cardBoundNonneg hν
  obtain ⟨err, p, m, d⟩ := distLeErr_2 hValuePos_4 hν (cardBound_9 hπ₀ hπ) hz hξ
  exact ⟨err, p, m.trans (uniformBoundsLeCard (by norm_num) hπ₀ hπ), d⟩
section Compare
variable {N : FiniteMassSubmoduleSystem.{0} K} (hN : N.mass = 1) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
omit [Infinite K] in
private theorem distIdentity_71 (x y : M.F) :
    dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) = dist x y :=
  (FiniteMassSubmoduleSystem.isometryCone φ hφ).dist_eq x y
omit [Fintype ι] [Nonempty ι] in
private theorem injectiveDataIdentity_4 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (s : K) : injectiveData hN ν ϑ r (fun i => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) σ s =
      FiniteMassSubmoduleSystem.mapFiltration φ hφ (injectiveData hM ν ϑ r z σ s) := by
  rw [injectiveDataEqLab hN h, injectiveDataEqLab hM h, expMemC,
    BinaryForms.appData φ hφ (dataInProof_2 (ν ∘ σ) h (lab ϑ r z σ)) _ rfl
      (fun v => (L2Filtration.stepIdentityApplyIteEq _ _ _ _).symm), ← FiniteMassSubmoduleSystem.coneIdentity_2]
  exact L2Filtration.ext (funext fun a => rfl)
omit [Field K] [Infinite K] in
private theorem jLeFinrank (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ} (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) :
    ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  by_contra! hNeInProof
  have low : ∀ σ, 2 * B - 2 * B * supportLeLog ν σ ≤ f σ := fun σ => by
    by_cases h : Function.Injective (ν ∘ σ)
    · simp [supportLeLog, h, (hNeInProof σ h).le]
    · simp [supportLeLog, h, h₀ σ]
  have e := Finset.expect_le_expect (s := Finset.univ) fun σ _ => low σ
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at e
  have b := mul_le_mul_of_nonneg_left (powBoundInProof_139 (r := r) hν) hB.le
  have c := mul_le_mul_of_nonneg_left (finrankLeMult two_ne_zero (by norm_num) (cardBoundNonneg hν) hπ)
    hB.le
  nlinarith
private theorem distLeMul_83 (L : SubBoundedLatticeHomData M hM) (L' : SubBoundedLatticeHomData N hN) (hValuePos_4 : 0 < ϑ)
    (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ))
    (hz' : ∀ i, StepStepConditionCondition (FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) ϑ (r * ϑ)) {ξ : L2Filtration L.S} {finiteIndexInProof : L2Filtration L'.S}
    (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (hAevalIffEval : L'.StepSubSubalgebraEndCondition ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) finiteIndexInProof) (s : K) :
    dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ξ)) (L'.evalIdentity_14 s finiteIndexInProof) ≤ 7 * √r * ϑ := by
  obtain ⟨e₁, p₁, m₁, d₁⟩ := distLeErr hM L hValuePos_4 hν hπ hz hξ
  obtain ⟨e₂, p₂, m₂, d₂⟩ := distLeErr hN L' hValuePos_4 hν hπ hz' hAevalIffEval
  have hB : (0 : ℝ) < 10 * r * ϑ ^ 2 := by
    have : (0 : ℝ) < ϑ := hValuePos_4
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  obtain ⟨σ, hσ, hf⟩ := jLeFinrank hν hπ hB (f := fun σ => e₁ σ + e₂ σ)
    (fun σ => add_nonneg (p₁ σ) (p₂ σ)) (by simp only [Finset.expect_add_distrib]; linarith)
  have a₁ := d₁ σ hσ s
  have a₂ := d₂ σ hσ s
  rw [injectiveDataIdentity_4 hM hN φ hφ hValuePos_4 hσ s] at a₂
  have triImpl := dist_triangle (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ξ))
    (FiniteMassSubmoduleSystem.mapFiltration φ hφ (injectiveData hM ν ϑ r z σ s)) (L'.evalIdentity_14 s finiteIndexInProof)
  rw [distIdentity_71, dist_comm (L.evalIdentity_14 s ξ)] at triImpl
  have hS : (7 * √(r : ℝ) * ϑ) ^ 2 = 49 * r * ϑ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  refine triImpl.trans (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ϑ.coe_nonneg)).2
  rw [hS]
  nlinarith [sq_nonneg (dist (injectiveData hM ν ϑ r z σ s) (L.evalIdentity_14 s ξ) -
    dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ (injectiveData hM ν ϑ r z σ s)) (L'.evalIdentity_14 s finiteIndexInProof))]
end Compare
omit hM in
private theorem inlBoundBound {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM) (hValuePos_4 : (0 : ℝ) < ϑ)
    (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ)
    (hz : ∀ i, StepCondition (z i) R) {ξ : L2Filtration L.S} (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) :
    ∃ ζ, L.StepSubSubalgebraEndCondition ν ϑ (fun i => (z i).discretize ϑ 0 hValuePos_4) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have h₂ := cardBound_9 (cardBoundNonneg hν) hπ
  obtain ⟨ζ, hζ, -⟩ := L.existsMatrixIsUnit hν hValuePos_4 (R := r * ϑ) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ hValuePos_4.le]) _
    fun i => (inlBound_4 hValuePos_4 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.evalBoundInProof hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using L2Filtration.distLeMul hValuePos_4 (z i) (θ := 0)
theorem appStepCondition {N : FiniteMassSubmoduleSystem.{0} K} (hN : N.mass = 1) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (L : SubBoundedLatticeHomData M hM)
    (L' : SubBoundedLatticeHomData N hN) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (hz : ∀ i, StepCondition (z i) R) {ξ : L2Filtration L.S}
    {finiteIndexInProof : L2Filtration L'.S} (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCondition ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) finiteIndexInProof) (s : K) :
    dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ξ)) (L'.evalIdentity_14 s finiteIndexInProof) ≤ 9 * √r * ϑ := by
  have hNNRealIdentity_4 : (0 : ℝ) < ϑ := hValuePos_4
  have r₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith : 1 * (ϑ : ℝ) ≤ r * ϑ) hNNRealIdentity_4
  have hR' : R ≤ r * ϑ := by linarith
  have hStepConditionIdentity_2 : ∀ x : M.F, StepCondition x R → StepCondition (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) R := fun x hx =>
    ⟨(congrArg (φ.app Unit) hx.1).trans φ.appEqTop,
      fun a ha => (congrArg (φ.app Unit) (hx.2 a ha)).trans φ.appEqBot⟩
  obtain ⟨ζ, hζ, hHR_6⟩ := inlBoundBound L hNNRealIdentity_4 hν hπ hR' hz hξ
  obtain ⟨ζ', hζ', hHR_4⟩ := inlBoundBound L' hNNRealIdentity_4 hν hπ hR'
    (z := fun i => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) (fun i => hStepConditionIdentity_2 _ (hz i)) hAevalIffEval
  have c := distLeMul_83 hM hN φ hφ L L' hValuePos_4 hν hπ ((Nat.cast_pos (α := ℝ)).1 (by linarith))
    (fun i => inlBound_4 hNNRealIdentity_4 (hz i) hR')
    (fun i => inlBound_4 hNNRealIdentity_4 (hStepConditionIdentity_2 _ (hz i)) hR') hζ hζ' s
  have t := dist_triangle4 (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ξ)) (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ζ))
    (L'.evalIdentity_14 s ζ') (L'.evalIdentity_14 s finiteIndexInProof)
  rw [distIdentity_71] at t
  have e₁ := (L.distBound_40 s ξ ζ).trans hHR_6
  have e₂ := (L'.distBound_40 s ζ' finiteIndexInProof).trans ((dist_comm ζ' finiteIndexInProof).trans_le hHR_4)
  have := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 r₁) hNNRealIdentity_4.le
  linarith
end ArithmeticProofFramework.ResidueGeometry
