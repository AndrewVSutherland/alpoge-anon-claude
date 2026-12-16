module
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.InvEqOneDivCardLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem powLeCoeffCondition_2 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      FamilyOperations.CoeffCondition_3 (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N) ρ (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 4, fun c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J u hu ρ hρ => ?_⟩
  intro X hX
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hPowEqPolynomial : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hsetImpl.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hV : IsUniformLocal fun o => zMod_2 (X o).1 (X o).2 := FamilyOperations.comapGt boxGtZMod X hX
  have hB : IsUniformLocal fun o => (X o).1 := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 X hX
  set R₀ : ℕ := ⌈(Fintype.card σ : ℝ) * (sc.G + 2)⌉₊ with hMatrixIdentity_8
  have hR₀ : (Fintype.card σ : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2) ≤ R₀ := by
    simpa using Nat.le_ceil ((Fintype.card σ : ℝ) * (sc.G + 2))
  obtain ⟨u₁, hu₁, hd₁⟩ := ArtinLSeries.BoxShearEstimates.ApproxBoxTheory.coeffConditionGtCard J (e.mvPolynomialDvdAeval u) (e.submoduleCondition_3 u) one_pos hR₀
    _ hV
  set e₂ : ℝ := (sc.T ^ (c₁ + 1))⁻¹ with wInProof_4
  have he₂ : 0 < e₂ := by positivity
  have hInvLeOneOfOneLeIdentity : e₂ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have independentInProof_2 : ArithmeticProofFramework.ResidueGeometry.H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    rw [IsUniformLocal.H hB, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hsetImpl.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * sc.T := by nlinarith
      _ = sc.T ^ 2 := by ring
  obtain ⟨lamSubmodule, hu₂, hd₂⟩ := ZeroFreeHalfPlane.algebraMapInProof_9 w hB.1 coefficientNormInProof he₂ hInvLeOneOfOneLeIdentity independentInProof_2
  have hβ : sc.T ^ c ≤ g.β := invLeInv.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hβ
  have hCoeffMemSubring : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ hPowEqPolynomial.le (by nlinarith) c).trans hG
  have hc4Impl : sc.T ^ (c₁ + 4) ≤ sc.G := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hCoeffMemSubring
  have hPosOfMulPosRightIdentity : 0 < sc.T ^ (c₁ + 1) := by positivity
  have powLePowIffRightOfLtOne : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  refine ⟨u₁ ⊞₂ lamSubmodule, ?_, ?_⟩
  · have hG0Impl : 0 ≤ sc.G := by linarith
    have hCardIdentity_122 : (R₀ : ℝ) ≤ Fintype.card σ * (sc.G + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))).le
    have hr2Impl : 10 * sc.T ^ 2 / e₂ = 10 * sc.T ^ (c₁ + 3) := by
      rw [wInProof_4, div_inv_eq_mul]; ring
    have hDimEqSizeDim : 10 * sc.T ^ (c₁ + 3) ≤ sc.G / 10 := by
      have : sc.T ^ (c₁ + 4) =     sc.T * sc.T ^ (c₁ + 3) := by ring
      have h0 : 0 ≤ sc.T ^ (c₁     + 3) := by positivity
      nlinarith
    have rangeConst : (Fintype.card σ : ℝ) * (sc.G + 2) ≤ sc.G * (sc.G + 2) :=
      mul_le_mul_of_nonneg_right   (hcard.trans hIndepGt) (by linarith)
    have mvPolynomialInProof_45 : sc.G ^ 2 * 100 ^ 3 ≤ sc.G ^ 5 := by
      have : (100 : ℝ) ^ 3 ≤ sc.G  ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h2 : 0 ≤ sc.G ^ 2 :=    by positivity
      nlinarith
    refine ArithmeticProofFramework.ResidueGeometry.StepCondition.mono (hu₁.box hu₂.range) ?_
    rw [hr2Impl, NNReal.coe_one, div_one]
    nlinarith
  · have hY : (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y X =
        (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (X o).1 (X o).2) ⊞₂
          entropyFiltration w.A.toGaussianGeometry (fun o => (X o).1) := by
      show _ ⊞₂ (1 : ℝ≥0) • _ = _
      rw [one_smul]
      rfl
    rw [hY]
    refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
    have hDistEqMulLeMulOfNonnegLeft : dist u₁ ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (X o).1 (X o).2)) ≤
        Fintype.card σ * sc.e := hd₁
    have qIdentity : sc.e ≤ (sc.T ^ (c₁ + 4))⁻¹ :=
      invLeInv.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
    have hsplit : (sc.T ^ (c₁ + 4))⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show c₁ + 4 = c₁ + 1 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ, mul_inv, mul_inv, mul_inv]
    have hSumMemRange_7 : (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by rw [pow_succ, mul_inv]
    have hTT : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ hPowEqPolynomial.ne'
    have hA : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    have hInvPosIdentity : 0 ≤ sc.T⁻¹ := by positivity
    have h1 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
      mul_le_mul hcard qIdentity sc.valuePos.le hPowEqPolynomial.le
    rw [hsplit, hSumMemRange_7] at h1
    rw [wInProof_4, hSumMemRange_7] at hd₂
    have h3 : sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T * sc.T⁻¹) * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) by ring, hTT, one_mul]
    rw [h3] at h1
    have hMulNonneg_2 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left powLePowIffRightOfLtOne hA
    have hPowEqBy_363 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by
      have h01Impl : sc.T⁻¹ * sc.T⁻¹ ≤ 1 := by nlinarith
      have : 0 ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := mul_nonneg hA hInvPosIdentity
      calc (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ = ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * (sc.T⁻¹ * sc.T⁻¹) := by ring
        _ ≤ ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * 1 := mul_le_mul_of_nonneg_left h01Impl this
        _ = _ := mul_one _
    linarith

end ArtinLSeries.BoxTileEstimates.InvEqOneDivCardLeTheory
