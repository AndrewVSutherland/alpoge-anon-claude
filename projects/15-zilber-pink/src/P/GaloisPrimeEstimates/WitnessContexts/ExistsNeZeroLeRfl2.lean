module
public import P.GaloisPrimeEstimates.WitnessContexts.Submodule
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.WitnessContexts.MemToListToNNReal
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ValuationSubringBound
public import P.GaloisPrimeEstimates.WitnessContexts.CardIdentity
public import P.GaloisPrimeEstimates.WitnessContexts.OneIdentity
public import P.GaloisPrimeEstimates.WitnessContexts.ExistsNeZeroOfApply
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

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

open Classical in
theorem existsNeZeroLeRfl_3 (hH : NeZeroMeasurableConditionCondition L) : ∃ ctxInProof_2 : ℕ, 10 ≤ ctxInProof_2 ∧ ∀ c₂ : ℕ, ctxInProof_2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
      σ = 1 →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74; ∀ p (hp : p ∈ Ps),
      spanUnivSubmodule w J X V U.lv.subringMvPolynomial s p ≤ logCard_5 sc g iA Θ s p := by
  obtain ⟨ctxInProof_2, h10Impl, hG⟩ := IsGaloisLetITheory.existsNeZeroOfApply hH
  refine ⟨ctxInProof_2, h10Impl, fun c₂ hc₂ cF hcF => ?_⟩
  obtain ⟨hCtx, hG'⟩ := hG c₂ hc₂ cF hcF
  clear hG
  obtain ⟨hOneIdentity_30, hN⟩ := IsGaloisLetITheory.oneIdentity_78 (L := L) c₂ cF
  refine ⟨max (max hCtx hOneIdentity_30) 10, fun c hc => ?_⟩
  have hcg : hCtx ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcnImpl : hOneIdentity_30 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hC1Nonneg : 10 ≤ c := le_trans (le_max_right _ _) hc
  intro w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC hσ U p hp
  letI := U.lv.letIInProof_74
  have hMulBound_26 : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have sqrtLog_7 : radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) ≤ sc.T ^ 3 := by
    have h2 := hN c hcnImpl w sc g σ κ iA tA S q J Θ X V Ps s hC hσ U
    have h0 : 0 ≤ radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) := valueNonneg _
    by_contra hcon
    push_neg at hcon
    have : (sc.T ^ 3) ^ 2 < radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) ^ 2 := by
      have h3 : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  clear hN
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hCStrictBound : sc.T ^ c ≤ g.β := hC.logBound.1.2.2.2.1
  have hβ : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof hC1Nonneg) hCStrictBound
  have filterInProof_54 : (0 : ℝ) < g.β := lt_of_lt_of_le (by positivity) hβ
  have hT2Impl : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  have indepInProof_41 := (iffCardSubmoduleIndep (E := fun α o => (X α o, V α o))).1 hC.valuationIdentity_2
  have hXLeExp : ∀ α, IsUniformLocal (X α) := fun α => IsUniformLocal.computableGt (indepInProof_41.1 α)
  have singleInProof_50 : MutuallyIndependent X := ZeroFreeHalfPlane.locLocGt indepInProof_41.2 (fun α (x : expIdentity w.D (q α) × Θ α) => x.1)
  have hX : IsUniformLocal fun o α => X α o := iffCardSubmoduleIndep.2 ⟨hXLeExp, singleInProof_50⟩
  obtain ⟨s', hs'⟩ : ∃ s' : κ → ℝ≥0, s' = fun α => (s α p).toNNReal := ⟨_, rfl⟩
  have hWeights : ∀ α, (s' α : ℝ) = s α p := fun α => by
    rw [hs']; exact Real.coe_toNNReal _ (hC.weights α p).1
  obtain ⟨valuationSubringInProof_6, hValuationSubringBound_2⟩ : ∃ m : ℝ≥0, m = Finset.univ.sup s' := ⟨_, rfl⟩
  have hle : ∀ α, s' α ≤ valuationSubringInProof_6 := fun α => hValuationSubringBound_2 ▸ Finset.le_sup (Finset.mem_univ α)
  obtain ⟨t, ht⟩ : ∃ t : κ → ℝ≥0, t = fun α => s' α / valuationSubringInProof_6 := ⟨_, rfl⟩
  have hst : s' = valuationSubringInProof_6 • t := by
    funext α
    rw [ht, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : valuationSubringInProof_6 = 0
    · have : s' α = 0 := le_antisymm (h0 ▸ hle α) (by positivity)
      rw [this, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  have ht1Impl : ∀ α, t α ≤ 1 := fun α => by rw [ht]; exact div_le_one_of_le₀ (hle α) (by positivity)
  have hValuationSubringEqBy : (valuationSubringInProof_6 : ℝ) ≤ g.β * sc.T := by
    have : valuationSubringInProof_6 ≤ (g.β * sc.T).toNNReal :=
      hValuationSubringBound_2 ▸ Finset.sup_le fun α _ => by rw [hs']; exact Real.toNNReal_le_toNNReal (hC.weights α p).2
    have h' := NNReal.coe_le_coe.2 this
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  have hDistGtToNNReal := IsGaloisLetITheory.letIInProof_11 w sc g σ κ iA tA S q J Θ X V Ps s hC U p
  have hupImpl := IsGaloisLetITheory.valuationSubringBound w p X hX (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) s' t valuationSubringInProof_6 hst
  have hglue := hG' c hcg w sc g σ κ iA tA S q J Θ X V Ps s hC hσ U p hp t ht1Impl
  clear hG'
  have hInlEqRes : resInProof_3 w p U.lv.hExpIdentityIdentity Sum.inl t = normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (X α)) t := by
    have hE : ∀ α, submoduleInProof_48 p (U.lv.hExpIdentityIdentity (Sum.inl α)) = submoduleInProof_48 p (X α) := fun α => by rw [U.lv.hInlIdentity]; rfl
    unfold resInProof_3
    exact congrArg (fun F => normLeBoundedContinuousFunction (w.A.res p.1.P) F t) (funext hE)
  rw [hInlEqRes] at hglue
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) :=
    IsGaloisLetITheory.cardIdentity_39 p fun a => by
      have := (hC.idealNeZero p hp).1 a
      rwa [hσ, one_smul] at this
  rw [hcard] at hglue
  have hctr : radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity).shiftByNegFirstMoment ≤ sc.T ^ 3 := le_trans (L2Filtration.rBound_2 (FiniteMassSubmoduleSystem.matrixEqRange.trans w.W.mass) _) sqrtLog_7
  have hE1 : U.sc₂.T ^ (-10 : ℤ) ≤ ((sc.T ^ 4)⁻¹) ^ 2 := by
    rw [hT2Impl, show ((sc.T ^ 30) ^ (-10 : ℤ)) = (sc.T ^ 300)⁻¹ by rw [zpow_neg, zpow_ofNat, ← pow_mul], inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hE0 : 0 ≤ U.sc₂.T ^ (-10 : ℤ) := by rw [hT2Impl]; positivity
  have hsq : √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 4)⁻¹ := by
    calc √(U.sc₂.T ^ (-10 : ℤ)) ≤ √(((sc.T ^ 4)⁻¹) ^ 2) := Real.sqrt_le_sqrt hE1
      _ = (sc.T ^ 4)⁻¹ := Real.sqrt_sq (by positivity)
  have hPowIdentity_16 : U.sc₂.T ^ (-10 : ℤ) ≤ (sc.T ^ 8)⁻¹ := by
    calc _ ≤ ((sc.T ^ 4)⁻¹) ^ 2 := hE1
      _ = (sc.T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have realInProof_64 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (sc.T ^ 3)⁻¹ := by
    have h1 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 3)⁻¹ := by
      calc sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ sc.T * (sc.T ^ 4)⁻¹ := by gcongr
        _ = (sc.T ^ 3)⁻¹ := by field_simp
    have h2 : (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
    linarith
  have hPowNonneg : 0 ≤ sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by positivity
  have hsum : (valuationSubringInProof_6 : ℝ) * ∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hWeights α, hst, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hs0 : (0 : ℝ) ≤ valuationSubringInProof_6 := valuationSubringInProof_6.2
  have hb : (w.surjectiveIffValuation p).b (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) ((w.surjectiveIffValuation p).isUnitIffEval (submoduleInProof_115 w p X s')) ≤
      ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) + g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * sc.T ^ 3 := by
    refine hupImpl.trans ?_
    have hm : (valuationSubringInProof_6 : ℝ) * conePairing (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)) (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (X α)) t) ≤
        (valuationSubringInProof_6 : ℝ) * (∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) +
          (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hs0
      linarith [hglue]
    have hm2Impl : (valuationSubringInProof_6 : ℝ) * (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ)) ≤ g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) :=
      mul_le_mul hValuationSubringEqBy realInProof_64 hPowNonneg (by positivity)
    rw [mul_add, hsum] at hm
    linarith
  have hIteratedPreimageEqAlgebraMap : s' = fun α => (s α p).toNNReal := hs'
  rw [hIteratedPreimageEqAlgebraMap] at hb
  have hR : logCard_5 sc g iA Θ s p = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
      g.β / sc.T := by
    simp only [logCard_5, mul_add, Finset.sum_add_distrib]
    ring
  have hη : 0 ≤ g.η := le_trans (by positivity) hC.eta
  have hLogIdentity_32 : 0 ≤ Real.log (g.β * sc.T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ coefficientNormInProof) hβ) coefficientNormInProof)
  have hrestImpl : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) := by
    refine Finset.sum_nonneg fun α _ => ?_
    have := (hC.weights α p).1
    positivity
  have finsuppSingle_53 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * (2 * sc.T ^ 3) ≤ g.β / sc.T := by
    have e1 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) = 2 * g.β / sc.T ^ 2 := by field_simp
    have a1 : 2 * g.β / sc.T ^ 2 ≤ g.β / (2 * sc.T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ g.β * sc.T * (sc.T - 4) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have h6Impl : (8 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    have hPrimrecSuccEqTotalDegree : 8 * sc.T ^ 4 ≤ sc.T ^ 10 := by
      calc 8 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right h6Impl (by positivity)
        _ = sc.T ^ 10 := by ring
    have a2 : 2 * (2 * sc.T ^ 3) ≤ g.β / (2 * sc.T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have a3 : g.β / (2 * sc.T) + g.β / (2 * sc.T) = g.β / sc.T := by field_simp; ring
    rw [e1]
    linarith
  have coefficientNormMvPolynomial : 0 ≤ sc.T ^ 3 := by positivity
  rw [hR]
  linarith [hDistGtToNNReal, hb, finsuppSingle_53, hrestImpl]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
