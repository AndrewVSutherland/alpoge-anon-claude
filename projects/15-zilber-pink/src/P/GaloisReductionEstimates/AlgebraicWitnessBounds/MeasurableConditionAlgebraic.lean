module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.ResidueVariableParts.ValuationCondition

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

def quantitativeInProof_2 (p : valuationSubringInProof L) : ℝ := (quantitativeInProof p : ℝ) ^ (logIdealRingHom p - 1)

structure ValuationSubringLogBoundTEqTEqData (w : PairMemDomUpperData L) (c₂ cF : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L)
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  logBound : w.RpowNonnegCondition c₂ sc g
  hCFBound : c₂ ≤ cF
  T_eq : sc.T = realInProof ^ 30
  hRealBound : 100 ≤ realInProof
  eta : realInProof⁻¹ ≤ g.η
  algebraMapLeS : w.algebraMapInProof ^ 10 ≤ realInProof
  frob : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ quantitativeInProof p
  hAlgebraMapStrictBound_2 : w.algebraMapInProof < (quantitativeInProof p : ℝ)
  primrecSuccNonneg : (quantitativeInProof p : ℝ) ^ Fintype.card w.D ≤ realInProof
  card : (Fintype.card κ : ℝ) ≤ realInProof
  hLogBound_26 : sc.n * Real.log sc.Y ≤ realInProof
  iA : κ → ℕ
  hLogBound_12 : ∀ α, logInProof_33 g (iA α) (quantitativeInProof_2 p) ≤ g.K
  hExpLeMul_2 : ∀ α, g.β * Real.exp (iA α * g.η) ≤ g.β * realInProof
  tEq : UltrafilterTendstoAtTopRepData
  hTEqIdentity : tEq.ω = sc.ω ∧ tEq.n = sc.n ∧ tEq.Y = sc.Y ∧ tEq.T = sc.T ∧ tEq.τ = sc.τ
  U : w.NeZeroCardLogPartData tEq σ κ (fun α => icoIndicatorLog g (iA α) (quantitativeInProof_2 p)) g.β cF
  good : U.ValuationCondition sc (sc.T ^ 5)⁻¹
  Γ : ℕ
  hPowIdentity_2 : ∃ k : ℕ, Γ = quantitativeInProof p ^ k
  hRealBound_2 : (g.β * realInProof) ^ 3 ≤ (Γ : ℝ)
  hRealBound_4 : (Γ : ℝ) ≤ (g.β * realInProof) ^ 4

variable {w : PairMemDomUpperData L} {c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

def ValuationSubringLogBoundTEqTEqData.NumberFieldCloseLogHeightSetupData (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.Γ ^ 2 ∣ N ∧ K.tEq.Y ^ K.tEq.n * (g.β * K.tEq.T) ^ (cF : ℝ) * (K.Γ : ℝ) ^ 4 ≤ N ∧
    (Fintype.card w.D : ℝ) * Real.log N ≤ realInProof

def ValuationSubringLogBoundTEqTEqData.CardLogCondition (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.tEq.Y ^ K.tEq.n * (g.β * K.tEq.T) ^ (cF : ℝ) ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ realInProof

theorem ValuationSubringLogBoundTEqTEqData.inlInrOneLeIffNeZero (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) {N : ℕ} (h : K.NumberFieldCloseLogHeightSetupData N) : K.CardLogCondition N := by
  obtain ⟨inlInr, hdvd, hlowImpl, differentiableOnEqExp⟩ := h
  refine ⟨inlInr, ?_, differentiableOnEqExp⟩
  have hValueNonneg_44 : K.Γ ≠ 0 := by
    rintro hΓ
    rw [hΓ] at hdvd
    exact inlInr (by simpa using hdvd)
  have hOneBound_42 : (1 : ℝ) ≤ (K.Γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hValueNonneg_44
  have hPowEqOneLePow_34 : (1 : ℝ) ≤ (K.Γ : ℝ) ^ 4 := one_le_pow₀ hOneBound_42
  have hNBound_4 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt (K.tEq.Y ^ K.tEq.n * (g.β * K.tEq.T) ^ (cF : ℝ)) 0 with h0 | h0
  · exact h0.trans hNBound_4
  · exact (le_mul_of_one_le_right h0.le hPowEqOneLePow_34).trans hlowImpl

theorem ValuationSubringLogBoundTEqTEqData.inlInrLeSelfPow (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) {N : κ → ℕ} (h : ∀ α, K.CardLogCondition (N α)) :
    K.U.IntegralIdentityLogCondition N := by
  intro α
  obtain ⟨inlInr, hlowImpl, differentiableOnEqExp⟩ := h α
  refine ⟨inlInr, hlowImpl, ?_⟩
  have h1 : (1 : ℝ) ≤ realInProof := by linarith [K.hRealBound]
  have hPowBound_74 : realInProof ≤ realInProof ^ 30 := le_self_pow₀ h1 (by norm_num)
  rw [K.hTEqIdentity.2.2.2.1, K.T_eq]
  linarith

def ValuationSubringLogBoundTEqTEqData.MeasurableConditionAlgebraic (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) {ν : Type} (AlgebraicNumbersImpl : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, MeasurableCondition sc.n (a i) ∧ g.LamCondition (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.CardLogCondition (AlgebraicNumbersImpl γ)

theorem ValuationSubringLogBoundTEqTEqData.tEq_2 (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) {N : κ → ℕ} (h : ∀ α, K.NumberFieldCloseLogHeightSetupData (N α)) :
    K.U.IntegralIdentityLogCondition N :=
  K.inlInrLeSelfPow fun α => K.inlInrOneLeIffNeZero (h α)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
