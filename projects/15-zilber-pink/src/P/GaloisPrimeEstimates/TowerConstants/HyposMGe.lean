module
public import P.GaloisPrimeEstimates.TowerConstants.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ZeroFreeHalfPlane.DepTauCardDepData

def logInProof_51 (m : ℕ) : ℝ := memIcc (mGe m) / (96 * logInProof_9 (mGe m))

private theorem mulBoundInProof_246 {m : ℕ} (hm : 12 ≤ m) :
    12 ≤ memIcc (mGe m) ∧ memIcc (mGe m) ≤ m ∧ 3 * m ≤ 4 * memIcc (mGe m) := by
  unfold memIcc mGe
  omega

private theorem oneLtLog_5 {m : ℕ} (hm : 12 ≤ m) : 1 < Real.log (memIcc (mGe m)) := by
  have h12 : (12 : ℝ) ≤ memIcc (mGe m) := by exact_mod_cast (mulBoundInProof_246 hm).1
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

private theorem oneLeLog_22 {m : ℕ} (hm : 12 ≤ m) : 1 ≤ logInProof_9 (mGe m) := by
  unfold logInProof_9
  linarith [oneLtLog_5 hm]

private theorem logNonneg_64 {m : ℕ} (hm : 12 ≤ m) : 0 ≤ logInProof_51 m := by
  unfold logInProof_51
  have := oneLeLog_22 hm
  positivity

private theorem unfoldRangeFilterLe (B₁ : ℕ) (c μ : ℝ) (hB : 1 ≤ memIcc B₁) :
    existsLogCard B₁ c μ ≤ memIcc B₁ := by
  unfold existsLogCard rangeFilter_7
  refine max_le hB ?_
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

private theorem rangeEqIcc (f : ℕ → ℝ) (A : ℕ) :
    ∑ a ∈ Finset.range A, f (a + 1) = ∑ a ∈ Finset.Icc 1 A, f a := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem unfoldLe_10 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ mGe m := by
  unfold mGe; omega

private theorem unfoldLe_6 {m : ℕ} (hm : 12 ≤ m) :
    (2 : ℝ) ≤ memIcc (mGe m) ∧ (memIcc (mGe m) : ℝ) ≤ m := by
  have h1 : 2 ≤ memIcc (mGe m) := by unfold memIcc mGe; omega
  have h2 : memIcc (mGe m) ≤ m := by unfold memIcc mGe; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem oneLtLog_2 {m : ℕ} (hm : 12 ≤ m) : 1 < logInProof_9 (mGe m) := by
  unfold logInProof_9
  have h2 := (unfoldLe_6 hm).1
  have hl : Real.log 2 ≤ Real.log (memIcc (mGe m)) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

private theorem memIocMulLeMulOfNonnegRight (g : TendstoFinsetSumCondition) {x : ℝ} {i j : ℕ} (hij : i < j) (hi : x ∈ g.tendstoGtElimDistinct i)
    (hj : x ∈ g.tendstoGtElimDistinct j) : False := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi hj
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) g.hValuePos_2.le
  have h2 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) g.hValuePos.le
  linarith [hi.2, hj.1]

private theorem rangeLeC_2 (g : TendstoFinsetSumCondition) {x C : ℝ} (hC : 0 ≤ C) (S : ℕ → ℝ)
    (hS : ∀ i < g.K, x ∈ g.tendstoGtElimDistinct i → S i ≤ C) :
    ∑ i ∈ Finset.range g.K, S i * (g.tendstoGtElimDistinct i).indicator 1 x ≤ C := by
  by_cases hex : ∃ i ∈ Finset.range g.K, x ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact hS i (Finset.mem_range.1 hi) hx
    · intro j _ hji
      have hxj : x ∉ g.tendstoGtElimDistinct j := by
        intro hxj
        rcases lt_or_gt_of_ne hji with h' | h'
        · exact memIocMulLeMulOfNonnegRight g h' hxj hx
        · exact memIocMulLeMulOfNonnegRight g h' hx hxj
      rw [Set.indicator_of_notMem hxj, mul_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact hC
    · intro i hi
      rw [Set.indicator_of_notMem (hex i hi), mul_zero]

variable {g : TendstoFinsetSumCondition} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ} (h : MGeValuePosKPosMGeData g L m A k wd r iA tA)
include h

theorem logBound_124 : (m : ℝ) / (2000 * Real.log m) ≤ logInProof_51 m ∧ logInProof_51 m ≤ m := by
  have hm := h.m_ge
  obtain ⟨h12, hle, ltTransPolynomialIdentityLt⟩ := mulBoundInProof_246 hm
  have hMemIccIdentity_4 : (12 : ℝ) ≤ memIcc (mGe m) := by exact_mod_cast h12
  have maximalIdealValuation_2 : (memIcc (mGe m) : ℝ) ≤ m := by exact_mod_cast hle
  have hMemIccIdentity_3 : 3 * (m : ℝ) ≤ 4 * memIcc (mGe m) := by exact_mod_cast ltTransPolynomialIdentityLt
  have hL1Impl := oneLtLog_5 hm
  have logDiscr_23 : Real.log (memIcc (mGe m)) ≤ Real.log m := Real.log_le_log (by linarith) maximalIdealValuation_2
  have hm0 : (0 : ℝ) < m := by linarith
  unfold logInProof_51 logInProof_9
  constructor
  · have logInProof_153 : 0 < Real.log m := by linarith
    rw [div_le_div_iff₀ (by positivity)  (by positivity)]
    have h1 : (m : ℝ) * (96 * (6 * Real.log (memIcc (mGe m)))) ≤
        m * (96 * (6 * Real.log m)) :=   by gcongr
    nlinarith [mul_le_mul_of_nonneg_right hMemIccIdentity_3 (by linarith : (0 : ℝ) ≤ Real.log m)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem logLeRange {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.expInProof_8 L ≤ μ) :
    A * logInProof_51 m * regularizedInv (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, depthInProof_8 m A wd (r α) a (r α * μ) := by
  have hm := h.m_ge
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h.cartanMatrixPosDef
  have hmAImpl : (m : ℝ) ≤ A := by exact_mod_cast h.hMLeA
  have hWLeD := h.valuePos_10
  have hr := h.submoduleIffSub α hα
  have hr0 : r α ≠ 0 := by have := hr.1; intro h0; rw [h0] at this; norm_num at this
  have hj : 0 < g.expInProof_8 L := by
    unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11; exact mul_pos g.hValuePos (Real.exp_pos _)
  have hy : 0 < μ / wd := div_pos (by linarith) hWLeD
  have hB := unfoldLe_10 hm
  have hM := unfoldLe_6 hm
  have mvPowerSeriesPderiv := oneLtLog_2 hm
  have ihxInProof_3 := logIcc (B₁ := mGe m) (A := A) hB (by have := h.cartanMatrixPosDef; omega) hy
  set M : ℝ := (memIcc (mGe m) : ℝ) with hMdefImpl
  set Ω : ℝ := logInProof_9 (mGe m) with spaceBall
  set G : ℝ := regularizedInv (μ / wd) with hGdef
  have htermImpl : ∀ a, depthInProof_8 m A wd (r α) a (r α * μ) =
      depth (memIcc (mGe m)) (logInProof_32 (mGe m) A (a + 1)) (μ / wd) / (μ / wd) := by
    intro a
    unfold depthInProof_8
    rw [mul_div_mul_left μ wd hr0]
  simp_rw [htermImpl]
  rw [rangeEqIcc (fun a => depth (memIcc (mGe m)) (logInProof_32 (mGe m) A a) (μ / wd) / (μ / wd)) A]
  set S : ℝ := ∑ a ∈ Finset.Icc 1 A,
    depth (memIcc (mGe m)) (logInProof_32 (mGe m) A a) (μ / wd) / (μ / wd) with hSdef
  have hminImpl : (1 + M * Ω / A) * min 1 (1 / (μ / wd)) ≤ 1 + M * Ω / A :=
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have h1 : M / 96 * G - (1 + M * Ω / A) ≤ Ω / A * S := by
    have := (abs_le.mp (ihxInProof_3.trans hminImpl)).1
    linarith
  have hValuePos_34 : 0 < Ω := by linarith
  have hA0Impl : (0 : ℝ) < A := by linarith
  have hInjectiveEqFaithfulSMul : (A : ℝ) / Ω ≤ A := div_le_self hA0Impl.le mvPowerSeriesPderiv.le
  have key : (A : ℝ) * (M / (96 * Ω)) * G - A / Ω - M = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := by
    field_simp
    ring
  have key2Impl : S = (A / Ω) * (Ω / A * S) := by field_simp
  have hk : logInProof_51 m = M / (96 * Ω) := rfl
  rw [hk]
  calc (A : ℝ) * (M / (96 * Ω)) * G - 100 * A ≤ A * (M / (96 * Ω)) * G - A / Ω - M := by linarith
    _ = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := key
    _ ≤ (A / Ω) * (Ω / A * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = S := key2Impl.symm

theorem rangeLeLog_3 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.expInProof_8 L ≤ μ) :
    ∑ a ∈ Finset.range A, (towerConstants_2 h α a hα).rangeIndicator (r α * μ) ≤
      A * logInProof_51 m * regularizedInv (μ / wd) + 100 * A := by
  classical
  set B₁ := mGe m with hMatrix_24
  have hm := h.m_ge
  have hB₁ : 2 ≤ B₁ := by simp only [hMatrix_24, mGe]; omega
  have hmw : memIcc B₁ ≤ m := by simp only [hMatrix_24, mGe, memIcc]; omega
  have hMemIccEqMGe : 12 ≤ memIcc B₁ := by simp only [hMatrix_24, mGe, memIcc]; omega
  have hMem_22 : memIcc B₁ ≤ A := hmw.trans h.hMLeA
  have hOneBound_33 : 1 ≤ logInProof_9 B₁ := by
    unfold logInProof_9
    have h12 : (12 : ℝ) ≤ memIcc B₁ := by exact_mod_cast hMemIccEqMGe
    have he : Real.exp 1 ≤ memIcc B₁ := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  have mvPowerSeriesPderiv : 0 < logInProof_9 B₁ := by linarith
  have hr := h.submoduleIffSub α hα
  have hCompletionIdentityEqUnfold : 0 < r α := by linarith [hr.1]
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hMulLeAdd : g.β ≤ g.expInProof_8 L := by
    unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11
    have : 1 ≤ Real.exp (L * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  have hMinpolyIdentity_3 : 0 < μ := by linarith
  have hxj : g.expInProof_8 L < r α * μ := by nlinarith [hr.1]
  have hOneStrictBound_6 : ¬ r α * μ ≤ g.β := by linarith
  have hA0Impl : (0 : ℝ) < A := by exact_mod_cast h.cartanMatrixPosDef
  have hWLeD := h.valuePos_10
  have hypos : 0 < μ / wd := div_pos hMinpolyIdentity_3 hWLeD
  have hG0Impl : 0 ≤ regularizedInv (μ / wd) := valueNonneg_103 hypos
  have subgroupInProof_13 : regularizedInv (μ / wd) ≤ 4 := divLeIffLeOrGtLe hypos
  have hPderivIdentity : (0 : ℝ) ≤ memIcc B₁ := Nat.cast_nonneg _
  have hLogIdentity_6 : logInProof_51 m = memIcc B₁ / (96 * logInProof_9 B₁) := rfl
  have hValueNonneg_22 : 0 ≤ logInProof_51 m := by rw [hLogIdentity_6]; positivity
  have realInProof_62 : logInProof_51 m ≤ m / 96 := by
    rw [hLogIdentity_6]
    have hMemIccIdentity_5 : (memIcc B₁ : ℝ) ≤ m := by exact_mod_cast hmw
    calc (memIcc B₁ : ℝ) / (96 * logInProof_9 B₁) ≤ memIcc B₁ / 96 :=
          div_le_div_of_nonneg_left hPderivIdentity (by norm_num) (by linarith)
      _ ≤ m / 96 := by linarith
  have hC0Impl : 0 ≤ A * logInProof_51 m * regularizedInv (μ / wd) + 100 * A := by positivity
  simp only [TowerConstantsImpl.rangeIndicator, hOneStrictBound_6, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine rangeLeC_2 g hC0Impl _ ?_
  intro i _ hxi
  have hxiImpl := hxi
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hxiImpl
  have isIntegralInProof_182 : L ≤ i := by
    by_contra hc
    push Not at hc
    have h1 : ((i : ℝ) + 1) * g.η ≤ L * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc) hη.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hβ.le
    unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11 at hxj
    linarith [hxiImpl.2]
  have hft : ∀ a, ((towerConstants_2 h α a hα).finiteTypeEqSpec i : ℝ) = depthInProof_3 g L m A k wd (r α) (tA α) a i :=
    fun a => rfl
  simp only [hft, depthInProof_3, not_lt.2 isIntegralInProof_182, ↓reduceIte, ← hMatrix_24]
  by_cases hitImpl : i < tA α
  · simp only [hitImpl, ↓reduceIte]
    set yi := g.β * Real.exp (i * g.η) / (r α * wd) with hyi
    have hrw : 0 < r α * wd := mul_pos hCompletionIdentityEqUnfold hWLeD
    have hDivPosIdentity_8 : 0 < yi := div_pos (mul_pos hβ (Real.exp_pos _)) hrw
    have hyqImpl : μ / wd = r α * μ / (r α * wd) := (mul_div_mul_left μ wd hCompletionIdentityEqUnfold.ne').symm
    have hByIdentity_289 : yi ≤ μ / wd := by
      rw [hyqImpl]; exact div_le_div_of_nonneg_right hxiImpl.1.le hrw.le
    have elimDistinctLeAtTop : μ / wd ≤ Real.exp g.η * yi := by
      rw [hyqImpl, hyi, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp g.η) g.β, mul_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ hrw.le
      have : (i : ℝ) * g.η + g.η = ((i : ℝ) + 1) * g.η := by ring
      rw [add_comm, this]; exact hxiImpl.2
    have hmono := monotoneGtMul_2 hByIdentity_289
    simp only at hmono
    have hLe_48 : regularizedInv yi ≤ Real.exp g.η * regularizedInv (μ / wd) := by
      have h3 : μ / wd * regularizedInv (μ / wd) ≤ Real.exp g.η * yi * regularizedInv (μ / wd) :=
        mul_le_mul_of_nonneg_right elimDistinctLeAtTop hG0Impl
      have h4 : yi * regularizedInv yi ≤ yi * (Real.exp g.η * regularizedInv (μ / wd)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hDivPosIdentity_8
    have hexpImpl : Real.exp g.η - 1 ≤ 2 * g.η := by
      have := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.hLe_3])
      rw [abs_of_pos hη] at this
      exact (le_abs_self _).trans this
    have hMulEqMulInvOfSelf : regularizedInv yi ≤ regularizedInv (μ / wd) + 8 * g.η := by
      have : (Real.exp g.η - 1) * regularizedInv (μ / wd) ≤ (2 * g.η) * 4 :=
        mul_le_mul hexpImpl subgroupInProof_13 hG0Impl (by linarith)
      nlinarith
    rw [rangeEqIcc (fun a => (existsLogCard B₁ (logInProof_32 B₁ A a) yi : ℝ)) A]
    have hk := (abs_le.1 (logIcc_2 hB₁ hMem_22 hDivPosIdentity_8)).2
    set S := ∑ a ∈ Finset.Icc 1 A, (existsLogCard B₁ (logInProof_32 B₁ A a) yi : ℝ) with hS
    have hS1 : S ≤ A / logInProof_9 B₁ *
        (memIcc B₁ / 96 * regularizedInv yi + 7 * logInProof_9 B₁ + 1) := by
      have e : S = A / logInProof_9 B₁ * (logInProof_9 B₁ / A * S) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : A / logInProof_9 B₁ * (memIcc B₁ / 96 * regularizedInv yi + 7 * logInProof_9 B₁ + 1) =
        A * logInProof_51 m * regularizedInv yi + 7 * A + A / logInProof_9 B₁ := by
      rw [hLogIdentity_6]; field_simp
    have e2 : (A : ℝ) / logInProof_9 B₁ ≤ A := div_le_self hA0Impl.le hOneBound_33
    have e4 : logInProof_51 m * (8 * g.η) ≤ 1 := by
      have := h.hMulLeOne
      calc logInProof_51 m * (8 * g.η) ≤ m / 96 * (8 * g.η) :=
            mul_le_mul_of_nonneg_right realInProof_62 (by linarith)
        _ ≤ 1 := by nlinarith
    have e5 : A * logInProof_51 m * regularizedInv yi ≤
        A * logInProof_51 m * regularizedInv (μ / wd) + A * (logInProof_51 m * (8 * g.η)) := by
      have := mul_le_mul_of_nonneg_left hMulEqMulInvOfSelf (mul_nonneg hA0Impl.le hValueNonneg_22)
      linarith
    have e6 : A * (logInProof_51 m * (8 * g.η)) ≤ A * 1 := mul_le_mul_of_nonneg_left e4 hA0Impl.le
    linarith
  · simp only [hitImpl, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero]
    exact hC0Impl

theorem rangeLeLog_4 : ∑ a ∈ Finset.range A, (mGeLog m A k a : ℝ) ≤ 4 * A * logInProof_51 m + 100 * A := by
  have hm := h.m_ge
  obtain ⟨h12, hle, -⟩ := mulBoundInProof_246 hm
  have hB : 2 ≤ mGe m := by unfold mGe; omega
  have hAMembership : memIcc (mGe m) ≤ A := hle.trans h.hMLeA
  have hIndepIdentity_19 : (memIcc (mGe m) : ℝ) ≤ A := by exact_mod_cast hAMembership
  have mvPowerSeriesPderiv := oneLeLog_22 hm
  have hκ := logNonneg_64 hm
  have hA0Impl : (0 : ℝ) < A := by exact_mod_cast h.cartanMatrixPosDef
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  set μs : ℝ := 1 / (2 * (k : ℝ)) with hyposInProof
  have hμs : 0 < μs := by positivity
  set f : ℕ → ℝ := fun a => (existsLogCard (mGe m) (logInProof_32 (mGe m) A a) μs : ℝ) with hf
  have hsplit : ∑ a ∈ Finset.range A, (mGeLog m A k a : ℝ) ≤ f 0 + ∑ a ∈ Finset.Icc 1 A, f a := by
    have hsub : Finset.range A ⊆ insert 0 (Finset.Icc 1 A) := by
      intro a ha
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    calc ∑ a ∈ Finset.range A, (mGeLog m A k a : ℝ) = ∑ a ∈ Finset.range A, f a := by
          simp only [hf, mGeLog, hyposInProof]
      _ ≤ ∑ a ∈ insert 0 (Finset.Icc 1 A), f a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = f 0 + ∑ a ∈ Finset.Icc 1 A, f a := Finset.sum_insert (by simp)
  have rEqZero : f 0 ≤ A := by
    have := unfoldRangeFilterLe (mGe m) (logInProof_32 (mGe m) A 0) μs (by omega)
    have h' : (f 0 : ℝ) ≤ memIcc (mGe m) := by simp only [hf]; exact_mod_cast this
    linarith
  have key := logIcc_2 hB hAMembership hμs
  have hG := divLeIffLeOrGtLe hμs
  set S := ∑ a ∈ Finset.Icc 1 A, f a with hS
  set Ω := logInProof_9 (mGe m) with spaceBall
  have hValuePos_34 : 0 < Ω := by linarith
  have hLogBound_50 : Ω / A * S ≤ memIcc (mGe m) / 96 * regularizedInv μs + 7 * Ω + 1 := by
    have := (abs_le.mp key).2
    simp only [hS, hf]
    linarith
  have hSLeMul : S ≤ A * logInProof_51 m * regularizedInv μs + 7 * A + A / Ω := by
    have e1 : S = A / Ω * (Ω / A * S) := by field_simp
    have e2 : A / Ω * (memIcc (mGe m) / 96 * regularizedInv μs + 7 * Ω + 1) =
        A * logInProof_51 m * regularizedInv μs + 7 * A + A / Ω := by
      unfold logInProof_51
      rw [← spaceBall]
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left hLogBound_50 (by positivity)
  have hInjectiveEqFaithfulSMul : (A : ℝ) / Ω ≤ A := div_le_self hA0Impl.le mvPowerSeriesPderiv
  have hMaxBoundIdentity : (A : ℝ) * logInProof_51 m * regularizedInv μs ≤ A * logInProof_51 m * 4 :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  linarith

end ZeroFreeHalfPlane
