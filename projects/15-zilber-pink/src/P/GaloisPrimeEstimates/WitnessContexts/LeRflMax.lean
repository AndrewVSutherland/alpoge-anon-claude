module
public import P.GaloisPrimeEstimates.WitnessContexts.ExistsNeZeroLeRfl
public import P.GaloisPrimeEstimates.WitnessContexts.ExistsNeZeroLeRfl2
public import P.GaloisPrimeEstimates.WitnessContexts.ExistsNeZeroLeRfl4
public import P.GaloisPrimeEstimates.WitnessContexts.ExistsNeZeroLeRfl3
public import P.GaloisPrimeEstimates.WitnessContexts.ToNNRealMemToList
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logBound_402 {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * Real.log (β * T ^ 61) ≤ 200 * Real.log (β * T) := by
  have hT0Impl : 0 < T := by linarith
  have filterInProof_54 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hLogBound_42 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have pointsInProof_15 : 39 * Real.log T ≤ Real.log β := by
    have := Real.log_le_log (by positivity) hβ
    rwa [Real.log_pow] at this
  rw [Real.log_mul filterInProof_54.ne' (by positivity), Real.log_mul filterInProof_54.ne' hT0Impl.ne', Real.log_pow]
  push_cast
  linarith

theorem powLeMul_40 {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (hk0Impl : 0 ≤ k) (hk : k ≤ T) (hn0Impl : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have hT0Impl : 0 < T := by linarith
  have hknImpl : k * n ≤ T * T := mul_le_mul hk hn hn0Impl hT0Impl.le
  have h1 : k * (n * (β * (T ^ 50)⁻¹)) ≤ T * T * (β * (T ^ 50)⁻¹) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hknImpl (by positivity)
  refine h1.trans ?_
  have hPowEqIterateSuccApply_2 : 2 ≤ T ^ 47 := by
    have : (100 : ℝ) ≤ T ^ 47 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  rw [div_eq_mul_inv, show T * T * (β * (T ^ 50)⁻¹) = β * (T * T * (T ^ 50)⁻¹) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [show T ^ 50 = T * T * (T * T ^ 47) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact inv_anti₀ (by positivity) (by nlinarith)

open Classical in
theorem existsNeZeroLeRfl_10 (hH : NeZeroMeasurableConditionCondition L) : ∃ ctxInProof_2 : ℕ, 10 ≤ ctxInProof_2 ∧ ∀ c₂ : ℕ, ctxInProof_2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74; ∀ p (hp : p ∈ Ps),
      spanUnivSubmodule w J X V U.lv.subringMvPolynomial s p ≤ logCard_5 sc g iA Θ s p := by
  obtain ⟨a₁, ha₁, h₁⟩ := existsNeZeroLeRfl_3 hH
  obtain ⟨a₂, -, h₂⟩ := existsNeZeroLeRfl_2 hH
  obtain ⟨a₃, -, h₃⟩ := existsNeZeroLeRfl_4 hH
  refine ⟨max a₁ (max a₂ a₃), ha₁.trans (le_max_left _ _), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ ((le_max_left _ _).trans hc₂) cF hcF
  obtain ⟨b₂, hb₂⟩ := h₂ c₂ (((le_max_left _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  obtain ⟨b₃, hMulIdentity_15⟩ := h₃ c₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  refine ⟨max 39 (max b₁ (max b₂ b₃)), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp U
  have hLeMaxLeftIdentity_14 : 39 ≤ c := (le_max_left _ _).trans hc
  have hLeMaxLeftIdentity_12 : b₁ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hLeMaxLeftIdentity_11 : b₂ ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hLeMaxRightIdentity_21 : b₃ ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  by_cases hσ : σ = 1
  · exact hb₁ c hLeMaxLeftIdentity_12 w sc g σ κ iA tA S q J Θ X V Ps s hyp hσ U
  intro p hp
  have e1 := WeightsMemToListTheory.letIInProof_15 hyp U p hp
  have e2 := hb₂ c hLeMaxLeftIdentity_11 w sc g σ κ iA tA S q J Θ X V Ps s hyp hσ U p hp
  have e3Impl := hMulIdentity_15 c hLeMaxRightIdentity_21 w sc g σ κ iA tA S q J Θ X V Ps s hyp hσ U p hp
  have hT := sc.tEqLeSelfPowLe
  have hCStrictBound : sc.T ^ c ≤ g.β := hyp.logBound.1.2.2.2.1
  have hPowEqLeTrans_42 : sc.T ^ 39 ≤ g.β := le_trans (pow_le_pow_right₀ (by linarith) hLeMaxLeftIdentity_14) hCStrictBound
  have filterInProof_54 : 0 ≤ g.β := g.hValuePos.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have differentiableOnEqExp := logBound_402 hT hPowEqLeTrans_42
  have hn0Impl : (0 : ℝ) ≤ sc.n := by positivity
  have hErrBound := powLeMul_40 hT filterInProof_54 (by positivity) hyp.card hn0Impl sc.logLe_3
  have hD : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expInProof_20 g (iA α) / (quantitativeInProof p : ℝ)) +
      g.β * (sc.T ^ 50)⁻¹) ≤
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) +
        g.β / (2 * sc.T) := by
    have hsplit : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expInProof_20 g (iA α) / (quantitativeInProof p : ℝ)) +
        g.β * (sc.T ^ 50)⁻¹) = ∑ α, (16 * 5 * Real.log (g.β * sc.T ^ 61)) *
          (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
        (Fintype.card κ : ℝ) * (sc.n * (g.β * (sc.T ^ 50)⁻¹)) := by
      rw [← smul_eq_mul (Fintype.card κ : ℝ), ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [expInProof_20, quantitativeInProof]
      ring
    rw [hsplit]
    refine add_le_add (Finset.sum_le_sum fun α _ => ?_) hErrBound
    rw [show 200 * (sc.n : ℝ) * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) =
      (200 * Real.log (g.β * sc.T)) * (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right differentiableOnEqExp (by positivity)
  have hR : logCard_5 sc g iA Θ s p = ∑ α, s α p * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) + g.β / sc.T := by
    simp only [logCard_5, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [quantitativeInProof]
    ring
  have hT0Impl : 0 < sc.T := by linarith
  have hq : g.β / (4 * sc.T) + g.β / (2 * sc.T) ≤ g.β / sc.T := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hT0Impl]
    nlinarith [mul_pos hT0Impl hT0Impl]
  rw [hR]
  linarith

theorem leRflMax (hH : NeZeroMeasurableConditionCondition L) : CardCondition_12 L := by
  obtain ⟨c₂, hc₂, hcap⟩ := existsNeZeroLeRfl_10 hH
  obtain ⟨cF, hcF, hsetImpl⟩ := existsNeZeroLeRfl hH c₂ hc₂
  obtain ⟨c₁, hc₁⟩ := hcap c₂ le_rfl cF hcF
  obtain ⟨c₃, hc₃⟩ := hsetImpl cF le_rfl
  refine ⟨max c₁ c₃, ?_⟩
  intro w sc g hAddLeFoldl hLe_65 σ κ _ _ hcard iA tA hILtBase S hGenIdentity primeCondition_24 hbelow q _ hCardBound_12 J Θ _ _ _ hIocEqBy X V hunif Ps
    hprimes s hCovers_6
  have hyp : NeZeroSubmoduleExpIdentityPhiData w (max c₁ c₃) sc g σ iA tA S q X V Ps s :=
    ⟨hAddLeFoldl, hLe_65, hcard, hILtBase, hGenIdentity, primeCondition_24, hbelow, hCardBound_12, hIocEqBy, hunif, hprimes, hCovers_6⟩
  obtain ⟨U⟩ := hc₃ (max c₁ c₃) (le_max_right _ _) w sc g σ κ iA tA S q J Θ X V Ps s hyp
  have htop := hc₁ (max c₁ c₃) (le_max_left _ _) w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  exact ⟨U.lv.carrierInProof, U.lv.carrierValuationIdentity_2, U.lv.carrierValuationIdentity, U.lv.Z, U.lv.subringMvPolynomial, U.lv.valuationIdentity_2, U.lv.topInProof_2, U.lv.fix, U.lv.filterLeB, U.lv.approx,
    fun p hp => htop p hp⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
