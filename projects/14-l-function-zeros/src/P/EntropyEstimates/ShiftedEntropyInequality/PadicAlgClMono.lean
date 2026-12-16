module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem padicAlgCl.mono {c c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : padicAlgCl c sc g) (hc : c' ≤ c) : padicAlgCl c' sc g := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  have hβ : 1 ≤ g.β := le_trans h1 h.logBound.2.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hG : (1 : ℝ) ≤ sc.G := le_trans hT sc.maxBound
  exact ⟨ParWidthFactorialBoundTestData.mono hc h.logBound, le_trans (pow_le_pow_right₀ logInProof_149 hc) h.factorialBound,
    le_trans (pow_le_pow_right₀ hG hc) h.hPowBound, h.subfieldIdentity_2⟩

theorem powBoundInProof_261 {C C' c c' r : ℕ} {ε : ℝ} (sc : UltrafilterTendstoAtTopRepData) (hε : 0 < ε) (hC : C' ≤ C) (hc : c' ≤ c) :
    ((C' : ℝ) / ε) ^ r * sc.T ^ c' ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hIntegrableGtMul : (C' : ℝ) / ε ≤ C / ε := div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le
  have h0 : (0 : ℝ) ≤ C' / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  exact mul_le_mul (pow_le_pow_left₀ h0 hIntegrableGtMul r) (pow_le_pow_right₀ hT hc) (by positivity)
    (pow_nonneg (h0.trans hIntegrableGtMul) r)

theorem powBoundInProof_232 (ϖ : ℝ≥0) {Θ : ℝ} (hΘ : 1 ≤ Θ) {a b : ℕ} (hab : a ≤ b) :
    (ϖ : ℝ) * Θ ^ a ≤ ϖ * Θ ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ hab) ϖ.coe_nonneg

theorem powBoundInProof_505 (sc : UltrafilterTendstoAtTopRepData) {qInProof : ℝ} (hR : 0 ≤ qInProof) {a b : ℕ} (hab : a ≤ b) :
    qInProof * sc.T ^ a ≤ qInProof * sc.T ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.tEqLeSelfPowLe]) hab) hR

theorem PairFilterLogUpdateCommData.mono {C c C' c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl hMap : ℕ} (h : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap) (hC : C' ≤ C) (hc : c' ≤ c) :
    PairFilterLogUpdateCommData C' c' sc g ε Θ r κ m N ϖ i₀ kl hMap := by
  have hΘ : (1 : ℝ) ≤ Θ := by linarith [h.leTransLe]
  refine { h with sizeLePow_2 := ?_, hPowBound_7 := ?_, posCardLe := ?_ }
  · exact le_trans (by exact_mod_cast hC) h.sizeLePow_2
  · exact le_trans (pow_le_pow_right₀ hΘ hc) h.hPowBound_7
  · exact le_trans (powBoundInProof_261 sc h.ε_pos hC hc) h.posCardLe

theorem valueNonneg_13 (sc : UltrafilterTendstoAtTopRepData) (k : ℕ) : 0 ≤ ResidueFamilyEstimates.oneInProof sc k :=
  Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _

theorem oneBound_59 (sc : UltrafilterTendstoAtTopRepData) (k : ℕ) : ResidueFamilyEstimates.oneInProof sc k ≤ 1 := by
  have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.tEqLeSelfPowLe]) (by linarith)

theorem analyticAtBound (sc : UltrafilterTendstoAtTopRepData) (k : ℕ) : ResidueFamilyEstimates.oneInProof sc k ≤ ResidueFamilyEstimates.oneInProof sc (k + 1) := by
  unfold ResidueFamilyEstimates.oneInProof
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.tEqLeSelfPowLe])
  have h0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  rw [pow_succ]
  nlinarith

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} in
theorem Le.lamInProof_2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ}
    {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X modInProof => (h.2 A X modInProof).trans hδ⟩

theorem padicAlgCl.oneLeMul {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : padicAlgCl c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  exact one_le_mul_of_one_le_of_one_le (le_trans h1 h.logBound.2.2.2.1) hT

theorem UnivFilterCondition_2.mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : UnivFilterCondition_2 K Q) (hK : K' ≤ K) :
    UnivFilterCondition_2 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem powLeQ_2 (sc : UltrafilterTendstoAtTopRepData) {qInProof q : ℝ} (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : qInProof * sc.T ^ b ≤ q) : qInProof * sc.T ^ a ≤ q := by
  rcases le_total 0 qInProof with hR | hR
  · exact le_trans (powBoundInProof_505 sc hR hab) h
  · have := pow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.tEqLeSelfPowLe]) a
    nlinarith

end ArtinLSeries.Filter
