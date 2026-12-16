module

public import P.ResidueGeometry.UnipotentAveraging.ExpMemC
public import P.ResidueGeometry.UnipotentAveraging.InjectiveLePow

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
open RadialMetricAction Finset

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev lab (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  subInProof_72 ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem injectiveDataEqLab (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hM ν ϑ r z σ s = (ϑ • (expMemC hM h (lab ϑ r z σ)).fiber (s, 1)).shift (-(r * ϑ)) :=
  dite_eq_left h

omit [Fintype ι] in
theorem injectiveDataEqZero_2 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injectiveData hM ν ϑ r z σ s = 0 :=
  dite_eq_right h

omit [Fintype ι] in
theorem injectiveDataEqLab_2 (h : Function.Injective (ν ∘ σ)) :
    injectiveData_2 hM ν ϑ r z σ = ϑ ^ 2 * (expMemC hM h (lab ϑ r z σ)).ringHomEqSupport := dite_eq_left h

omit [Fintype ι] in
theorem injectiveDataEqZero (h : ¬ Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem matrixIdentity_280 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    conePairing u (injectiveData hM ν ϑ r z σ s) =
      -(r * ϑ) * u.firstMoment + ϑ * conePairing u ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) := by
  rw [injectiveDataEqLab hM h, L2Filtration.matrixIdentity_26, matrixIdentity_2]
  ring

omit [Fintype ι] in
theorem injectiveDataEqLab_3 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).firstMoment = -(r * ϑ) + ϑ * ∑ v, val (lab ϑ r z σ v) := by
  have m : totalRank (M.Sub Unit) = 1 := hM
  rw [injectiveDataEqLab hM h, L2Filtration.natAbsEqAdd, L2Filtration.mulIdentity_2, sumIdentity_76, m]
  ring

omit [Fintype ι] in
theorem injectiveDataIdentity_3 (h : Function.Injective (ν ∘ σ)) (s : K) :
    radius (injectiveData hM ν ϑ r z σ s) ^ 2 =
      -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).firstMoment +
        ϑ * (-(r * ϑ) * ∑ v, val (lab ϑ r z σ v) +
          ϑ * radius ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) ^ 2) := by
  have m : totalRank (M.Sub Unit) = 1 := hM
  rw [injectiveDataEqLab_3 hM h, ← matrixEqPow (injectiveData hM ν ϑ r z σ s), injectiveDataEqLab hM h, L2Filtration.matrixIdentity_33,
    L2Filtration.matrixIdentity_26, matrixEqPow, valuationIdentity_3, L2Filtration.natAbsEqAdd, L2Filtration.mulIdentity_2, sumIdentity_76, m]
  ring

omit [Fintype ι] in
theorem stepConditionInjectiveData_2 (σ : Fin (2 * r) → ι) (s : K) : StepCondition (injectiveData hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injectiveDataEqLab hM h]
    rcases eq_or_ne ϑ 0 with rfl | hValuePos_4
    · simpa using (negNonposTransLt le_rfl : StepCondition (0 : M.F) 0)
    have hNNRealIdentity_4 : (0 : ℝ) < ϑ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hValuePos_4)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [L2Filtration.natAbsEqStep, sub_self, L2Filtration.stepBoundInProof hValuePos_4, zero_div]
      exact stepEqTop_7 hM h _ s
    · rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hValuePos_4]
      refine stepEqBot_6 hM h _ s ?_
      rw [lt_div_iff₀ hNNRealIdentity_4]
      push_cast
      linarith
  · rw [injectiveDataEqZero_2 hM h]
    exact negNonposTransLt (by positivity)

omit [Fintype ι] in
theorem injectiveDataLeMul (σ : Fin (2 * r) → ι) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ≤ r * ϑ :=
  rBound_6 hM (by positivity) (stepConditionInjectiveData_2 hM σ s)

omit [Fintype ι] in
theorem injectiveDataBound (h : Function.Injective (ν ∘ σ)) (s : K) :
    radius (injectiveData hM ν ϑ r z σ s) ^ 2 + injectiveData_2 hM ν ϑ r z σ ≤
      -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).firstMoment +
        ϑ * ∑ v, conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) := by
  have key := mul_le_mul_of_nonneg_left (powLeMatrix_14 hM h (lab ϑ r z σ) s)
    (sq_nonneg (ϑ : ℝ))
  simp only [Function.comp_apply] at key
  simp only [injectiveDataIdentity_3 hM h, injectiveDataEqLab_2 hM h, matrixIdentity_280 hM h, L2Filtration.matrixIdentityEq, sum_add_distrib,
    ← mul_sum]
  nlinarith

omit [Fintype ι] in
theorem distLeMul_73 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injectiveData hM ν ϑ r z (Function.update σ v i) s) (injectiveData hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  have d := distBound_145 hM h' (lab ϑ r z (Function.update σ v i)) h (lab ϑ r z σ) v
    (fun w hw => by simp [lab, Function.update_of_ne hw]) s
  rw [injectiveDataEqLab hM h', injectiveDataEqLab hM h, L2Filtration.distIdentity_17, RadialMetricAction.distIdentity]
  nlinarith [ϑ.2]

open Classical in
def supportLeLog (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem matrixLeUpdate (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    conePairing (L2Filtration.ofLatticeElement U) (injectiveData hM ν ϑ r z (Function.update σ v i) s) -
             conePairing (L2Filtration.ofLatticeElement U) (injectiveData hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * supportLeLog ν (Function.update σ v i) + r * ϑ * supportLeLog ν σ := by
  have bv (τ : Fin (2 * r) → ι) : (Function.Injective (ν ∘ τ) → supportLeLog ν τ = 0) ∧
      (¬ Function.Injective (ν ∘ τ) → supportLeLog ν τ = 1) :=
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have hn (τ : Fin (2 * r) → ι) := abs_le.1 ((mulLeOfLeOneLeftOneBoundLe (L := M.Sub Unit) hM U _).trans
    (injectiveDataLeMul (ν := ν) (ϑ := ϑ) (z := z) hM τ s))
  have hA := hn (Function.update σ v i)
  have hB := hn σ
  have h0 : (0 : ℝ) ≤ ϑ := ϑ.2
  by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    by_cases h : Function.Injective (ν ∘ σ)
  · have q := matrixLeDist_3 (L2Filtration.ofLatticeElement U) (0 : M.F) (injectiveData hM ν ϑ r z (Function.update σ v i) s)
      (injectiveData hM ν ϑ r z σ s)
    have e := mul_le_mul (oneBound_3 (L := M.Sub Unit) hM U)
      (distLeMul_73 (ϑ := ϑ) (z := z) hM v i h h' s) dist_nonneg zero_le_one
    rw [matrixEqZero_2, matrixEqZero_2] at q
    change _ ≤ radius (L2Filtration.ofLatticeElement U) * _ at q
    rw [(bv _).1 h', (bv _).1 h]
    linarith
  · rw [injectiveDataEqZero_2 hM h, matrixEqZero, (bv _).1 h', (bv _).2 h]
    nlinarith
  · rw [injectiveDataEqZero_2 hM h', matrixEqZero, (bv _).2 h', (bv _).1 h]
    nlinarith
  · rw [injectiveDataEqZero_2 hM h', injectiveDataEqZero_2 hM h, matrixEqZero, (bv _).2 h', (bv _).2 h]
    nlinarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem powBoundInProof_139 (hν : UnivFilterCondition ν π) : (𝔼 σ : Fin (2 * r) → ι, supportLeLog ν σ) ≤ 2 * r ^ 2 * π := by
  refine (injectiveLePow hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem matrixLePow_7 (hν : UnivFilterCondition ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤
        2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have first := updateIdentity_4
    (fun σ => conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v)))) v
  simp only [lab, Function.update_self] at first
  rw [expect_sub_distrib, ← first, ← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  have h0 : (0 : ℝ) ≤ r * ϑ := by positivity
  refine (expect_le_expect fun σ _ => expect_le_expect fun i _ =>
    matrixLeUpdate hM v i (subInProof_72 ϑ r (z i) v) (ν i)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, updateIdentity_4 (supportLeLog ν) v]
  nlinarith [mul_le_mul_of_nonneg_left (powBoundInProof_139 (r := r) hν) h0]

def integralIdentityCoeffIdentity (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  radius (injectiveData hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, conePairing (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem valueEqZero_227 (h : ¬ Function.Injective (ν ∘ σ)) : integralIdentityCoeffIdentity hM ν ϑ r z σ = 0 := by
  simp [integralIdentityCoeffIdentity, injectiveDataEqZero_2 hM h, injectiveDataEqZero hM h, valueEqZero_8, matrixEqZero]

theorem rangeLeAdd_3 (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    integralIdentityCoeffIdentity hM ν ϑ r z σ ≤
      ϑ * ∑ v, (conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
        𝔼 i, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · have key := injectiveDataBound (ϑ := ϑ) (z := z) hM h 0
    have e : (𝔼 i, conePairing (z i) (injectiveData hM ν ϑ r z σ (ν i))) =
        -(r * ϑ) * (injectiveData hM ν ϑ r z σ 0).firstMoment +
          ϑ * ∑ v, 𝔼 i, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)) := by
      simp only [stepIdentity_18 (NNReal.coe_pos.2 hValuePos_4) (hz _), injectiveDataEqLab_3 hM h, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, expect_sum_comm]
      rfl
    rw [integralIdentityCoeffIdentity, e, sum_sub_distrib, mul_sub]
    linarith
  · rw [valueEqZero_227 hM h]
    simp [injectiveDataEqZero_2 hM h, matrixEqZero]

theorem powBoundInProof_164 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, integralIdentityCoeffIdentity hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => rangeLeAdd_3 hM hValuePos_4 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => matrixLePow_7 hM hν v) ϑ.2).trans_eq ?_
  simp
  ring

end ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
