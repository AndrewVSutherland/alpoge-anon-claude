module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LinearIndependentIdentity
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRflOfApplyCtxData
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRfl
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisLetITheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ctxDivisibility {w : PairMemDomUpperData L} {c c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA tA : κ → ℕ} {S : κ → DepTauCardDepData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)}
    {V : ∀ α, MixedSampleSpace → Θ α} {Ps : Finset (valuationSubringInProof L)} (U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps) (p : valuationSubringInProof L)
    (hp : p ∈ Ps) : quantitativeInProof p ∣ (U.ctx p hp).Γ := by
  set K := U.ctx p hp
  obtain ⟨k, hk⟩ := K.hPowIdentity_2
  have hT : (100 : ℝ) ≤ sc.T := K.hRealBound
  have hT₂ : (1 : ℝ) ≤ U.sc₂.T := by
    rw [K.T_eq]; exact one_le_pow₀ (by linarith)
  have hβ₁ : g.β⁻¹ ≤ 1 := by
    have h1 := U.inner.2.2.1.2.1
    have h2 := U.inner.2.2.1.2.2
    have h3 : (U.sc₂.T ^ (4 * c₂ + 44))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT₂)
    linarith
  have hβ : 1 ≤ g.β := by
    have := g.hValuePos
    rwa [inv_le_one₀ this] at hβ₁
  have hgeImpl : (g.β * sc.T) ^ 3 ≤ (K.Γ : ℝ) := K.hRealBound_2
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exfalso
    rw [hk, h0, pow_zero] at hgeImpl
    have : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
    have : (1 : ℝ) < (g.β * sc.T) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    push_cast at hgeImpl
    linarith
  · rw [hk]; exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 h0)

open Classical in
theorem existsNeZeroOfApply (hH : NeZeroMeasurableConditionCondition L) : ∃ ctxInProof_2 : ℕ, 10 ≤ ctxInProof_2 ∧ ∀ c₂ : ℕ, ctxInProof_2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s → σ = 1 →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74; ∀ p (hp : p ∈ Ps),
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      conePairing (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)) (resInProof_3 w p U.lv.hExpIdentityIdentity Sum.inl t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) +
          sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by
  obtain ⟨hCtx, -, hg⟩ := linearIndependentIdentity (L := L) hH
  refine ⟨max 10 hCtx, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have h10Impl : 10 ≤ c₂ := le_trans (le_max_left _ _) hc₂
  have hgcImpl : hCtx ≤ c₂ := le_trans (le_max_right _ _) hc₂
  obtain ⟨c₁, h₁⟩ := neZeroLeRfl_6 (L := L) c₂ cF h10Impl
  obtain ⟨c₃, h₃⟩ := neZeroLeRfl_2 (L := L) c₂ cF h10Impl
  obtain ⟨c₄, h₄⟩ := neZeroLeRfl (L := L) c₂ cF h10Impl
  refine ⟨max c₁ (max c₃ c₄), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC _ U
  letI := U.lv.letIInProof_74
  intro p hp t ht
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc4Impl : c₄ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set K := U.ctx p hp with hK
  have hfam := U.hCtxIdentity p hp
  have hpos : K.U.IntegralIdentityLogCondition fun α => elimFind (Ps := Ps) g sc.T sc.n q (Sum.inl α) :=
    K.inlInrLeSelfPow fun α => hfam.2 (Sum.inl α)
  have hXLeExp : IsUniformLocal (fun o γ => U.lv.hExpIdentityIdentity γ o) := (indepIff.1 U.lv.hGt_3).1
  haveI : NeZero K.Γ := ⟨by
    obtain ⟨k, hk⟩ := K.hPowIdentity_2
    rw [hk]; exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E, hE, hI⟩ := isRatLeSqrt (κ → expIdentity w.D K.Γ) hXLeExp.1
  have hW : IsUniformLocal (fun o => ((fun γ => U.lv.hExpIdentityIdentity γ o), (fun α => E o α))) :=
    indepIff.2 ⟨hXLeExp, hE, hI.symm⟩
  have hdvd : quantitativeInProof p ∣ K.Γ := ctxDivisibility U p hp
  have hom : ∀ α, (Fintype.card w.D : ℝ) * K.Γ ≤ U.sc₂.τ * elimFind (Ps := Ps) g sc.T sc.n q (Sum.inl α) / 4 :=
    fun α => (h₁ c hc1 w sc g σ κ iA tA S q J Θ X V Ps s hC U p hp α).2
  have hcard := h₃ c hc3 w sc g σ κ iA tA S q J Θ X V Ps s hC U
  have sqrtLog_7 := h₄ c hc4Impl w sc g σ κ iA tA S q J Θ X V Ps s hC U
  have key := hg c₂ hgcImpl cF hcF w U.sc₂ (logLeFloor g sc.T) sc.T σ p κ K (QuantitativeCarrier κ Ps sc.n)
    (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S) _ U.lv.Λ le_rfl hfam hcard U.lv.hExpIdentityIdentity hXLeExp sqrtLog_7
    Sum.inl Sum.inl_injective hpos K.Γ (fun α o => E o α) hW hdvd hom 0 (Or.inl rfl) t ht 0 0 le_rfl
    (by simp) (by simp)
  simpa using key

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisLetITheory
