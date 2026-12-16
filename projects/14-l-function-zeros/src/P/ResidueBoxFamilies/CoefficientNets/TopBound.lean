module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.RationalPointApproximation.FamilyOperations.DDist
public import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam
public import P.ResidueBoxFamilies.CoefficientNets.CoeffConditionFam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.SqrtMulMulNegOfNegOfPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.LogRpowCeilPosTheory

private def artinLSeries_69 : SpecAlgebraicClosureCarrier → ℕ
  | none => 4
  | some _ => 3

private theorem artinLSeriesIdentity_10 (v : SpecAlgebraicClosureCarrier) : padicIntDistinct v = (artinLSeries_69 v : ℝ≥0) := by
  cases v <;> simp [padicIntDistinct, artinLSeries_69]

private theorem rpowNonnegLe (v : SpecAlgebraicClosureCarrier) : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by
  cases v <;> norm_num [padicIntDistinct]

private theorem artinLSeriesBound_3 (v : SpecAlgebraicClosureCarrier) : artinLSeries_69 v ≤ 4 := by
  cases v <;> simp [artinLSeries_69]

private theorem sumIdentity_446 (ρ : SpecAlgebraicClosureCarrier → ℕ) :
    sumInProof_4 (fun v => (ρ v : ℝ≥0)) = ((∑ i : Fin 3, artinLSeries_69 (artinLSeriesFilter_2 i) * ρ (artinLSeriesFilter_2 i) : ℕ) : ℝ≥0) := by
  simp only [sumInProof_4, artinLSeriesIdentity_10]
  push_cast
  rfl

private theorem famIdentity_22 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] (c : ℝ≥0) (F : ∀ α, FamImpl w (Γ α)) :
    FamImpl.smul c (FamImpl.productSubmodules F) = FamImpl.productSubmodules fun α => FamImpl.smul c (F α) := by
  apply ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.yIdentity_10
  funext X
  show c • boxSum Finset.univ (fun α => (F α).Y fun o => X o α) =
    boxSum Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold boxSum
  generalize (Finset.univ : Finset σ).toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, RadialMetricAction.boxIdentity, ih]

private theorem powPos_20 {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} (hR : ParWidthFactorialBoundTestData c sc g) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) : 0 < (ϖ : ℝ) ∧ (ϖ : ℝ)⁻¹ ≤ 3 * (sc.T ^ 8)⁻¹ := by
  have hArithmeticActionMemSubmodule : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hexpImpl : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have he0 := sc.valuePos
  have hValueNeZero_16 : 0 < (ϖ : ℝ) := by rw [hϖ]; positivity
  refine ⟨hValueNeZero_16, ?_⟩
  have hτ : sc.τ ≤ (sc.T ^ 8)⁻¹ := by
    have h1 := sc.hPowBound_2
    have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.addLeLog hT0Impl.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h4 : (1 / sc.T / sc.T) ^ 4 = (sc.T ^ 8)⁻¹ := by field_simp
    linarith
  have hSubfieldMembership : g.β⁻¹ ≤ (sc.T ^ 8)⁻¹ := hArithmeticActionMemSubmodule.trans hτ
  have hScEqBy_2 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]; nlinarith
  have h5 : (ϖ : ℝ)⁻¹ ≤ (2 / 5 * g.β)⁻¹ := inv_anti₀ (by positivity) hScEqBy_2
  have h6Impl : (2 / 5 * g.β)⁻¹ = 5 / 2 * g.β⁻¹ := by field_simp
  have h7 : (0 : ℝ) ≤ (sc.T ^ 8)⁻¹ := by positivity
  linarith

private theorem powBoundInProof_221 (sc : UltrafilterTendstoAtTopRepData) :
    0 ≤ ResidueFamilyEstimates.oneInProof sc 6 ∧ ResidueFamilyEstimates.oneInProof sc 6 ≤ ResidueFamilyEstimates.oneInProof sc 7 ∧ sc.T⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  refine ⟨by unfold ResidueFamilyEstimates.oneInProof; positivity, ?_, ?_⟩
  · unfold ResidueFamilyEstimates.oneInProof
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num
  · unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num

private theorem sqrtBound_3 {T Θ M Gc S ϖ δ' o o₁ e6 e7Impl : ℝ} (hT : 100 ≤ T) (hFrameIdentity_4 : 0 ≤ Θ) (hPowBound_3 : Θ ≤ T)
    (hM : 1 ≤ M) (hGLeMul : Gc ≤ M) (hG0Impl : 0 ≤ Gc) (hGT : Gc ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ 12 * Θ)
    (hϖ : 0 < ϖ) (hPowBound_122 : ϖ⁻¹ ≤ 3 * (T ^ 8)⁻¹) (hLe_2 : 0 ≤ δ') (ho : 0 ≤ o) (ho₁ : o₁ = 8 * Θ * (T ^ 10)⁻¹)
    (hValueNonneg_40 : 0 ≤ e6) (hLe_77 : e6 ≤ e7Impl) (hLe_56 : T⁻¹ ≤ e7Impl) :
    3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 / ϖ) +
        2 * (3 * ((2 * o₁ + 22 / ϖ) * Gc) + √(Gc * (3 * (10 * (1 + S) * o₁ + 100 * (1 + S) / ϖ) + e6) ^ 2)) ≤
      100 * (δ' + o + e7Impl) * √M := by
  have hT0Impl : 0 < T := by linarith
  have hTvImpl : T * T⁻¹ = 1 := mul_inv_cancel₀ hT0Impl.ne'
  set v := T⁻¹ with hvImpl
  have hv0Impl : 0 < v := inv_pos.mpr hT0Impl
  have hv1 : v ≤ 1 / 100 := by
    rw [hvImpl, inv_le_comm₀ hT0Impl (by norm_num)]
    norm_num
    linarith
  rw [← inv_pow] at hPowBound_122 ho₁
  rw [← hvImpl] at hPowBound_122 ho₁
  set q := ϖ⁻¹ with hq
  have hq0Impl : 0 < q := inv_pos.mpr hϖ
  simp only [div_eq_mul_inv]
  rw [← hq]
  have hValueNonneg_85 : 0 ≤ o₁ := by
    rw [ho₁]
    exact mul_nonneg (mul_nonneg (by norm_num) hFrameIdentity_4) (pow_nonneg hv0Impl.le _)
  have hPowEqBy_602 : o₁ ≤ 8 * v ^ 9 := by
    rw [ho₁]
    have h1 : Θ * v ^ 10 ≤ T * v ^ 10 := mul_le_mul_of_nonneg_right hPowBound_3 (pow_nonneg hv0Impl.le _)
    have h2 : T * v ^ 10 = v ^ 9 := by linear_combination v ^ 9 * hTvImpl
    have h3 : 8 * Θ * v ^ 10 = 8 * (Θ * v ^ 10) := by ring
    rw [h3]
    linarith
  have hMapRingHomIdentity : Gc * o₁ ≤ 8 * v ^ 8 := by
    have h1 : Gc * o₁ ≤ T * (8 * v ^ 9) := mul_le_mul hGT hPowEqBy_602 hValueNonneg_85 (by linarith)
    have h2 : T * (8 * v ^ 9) = 8 * v ^ 8 := by linear_combination 8 * v ^ 8 * hTvImpl
    linarith
  have hGLeMul_2 : Gc * q ≤ 3 * v ^ 7 := by
    have h1 : Gc * q ≤ T * (3 * v ^ 8) := mul_le_mul hGT hPowBound_122 hq0Impl.le (by linarith)
    have h2 : T * (3 * v ^ 8) = 3 * v ^ 7 := by linear_combination 3 * v ^ 7 * hTvImpl
    linarith
  have hPowEqLeSelfPow_10 : 1 + S ≤ 13 * T := by linarith
  have hPowEqLeTrans_10 : 0 ≤ 1 + S := by linarith
  have hSo : (1 + S) * o₁ ≤ 104 * v ^ 8 := by
    have h1 : (1 + S) * o₁ ≤ (13 * T) * (8 * v ^ 9) := mul_le_mul hPowEqLeSelfPow_10 hPowEqBy_602 hValueNonneg_85 (by linarith)
    have h2 : (13 * T) * (8 * v ^ 9) = 104 * v ^ 8 := by linear_combination 104 * v ^ 8 * hTvImpl
    linarith
  have hSqImpl : (1 + S) * q ≤ 39 * v ^ 7 := by
    have h1 : (1 + S) * q ≤ (13 * T) * (3 * v ^ 8) := mul_le_mul hPowEqLeSelfPow_10 hPowBound_122 hq0Impl.le (by linarith)
    have h2 : (13 * T) * (3 * v ^ 8) = 39 * v ^ 7 := by linear_combination 39 * v ^ 7 * hTvImpl
    linarith
  have hPowEqPowLePowOfLeOne_10 : v ^ 8 ≤ v ^ 7 := pow_le_pow_of_le_one hv0Impl.le (by linarith) (by norm_num)
  have hPowEqPowNonneg_17 : 0 ≤ v ^ 7 := pow_nonneg hv0Impl.le _
  set X := 3 * (10 * (1 + S) * o₁ + 100 * (1 + S) * q) + e6 with hX
  have hXe : X = 30 * ((1 + S) * o₁) + 300 * ((1 + S) * q) + e6 := by rw [hX]; ring
  have hClosedBallMembership : 0 ≤ X := by
    rw [hXe]
    have := mul_nonneg hPowEqLeTrans_10 hValueNonneg_85
    have := mul_nonneg hPowEqLeTrans_10 hq0Impl.le
    linarith
  have eqnsInProof_3 : X ≤ 15000 * v ^ 7 + e7Impl := by
    rw [hXe]
    linarith
  have hsG : √(Gc * X ^ 2) = √Gc * X := by
    rw [Real.sqrt_mul hG0Impl, Real.sqrt_sq hClosedBallMembership]
  rw [hsG]
  have hOneLeSM : 1 ≤ √M := Real.one_le_sqrt.mpr hM
  have hSqrtLeSqrtIdentity : √Gc ≤ √M := Real.sqrt_le_sqrt hGLeMul
  have k1Impl : √Gc * X ≤ √M * (15000 * v ^ 7 + e7Impl) :=
    mul_le_mul hSqrtLeSqrtIdentity eqnsInProof_3 hClosedBallMembership (by linarith)
  have k1' : √Gc * X ≤ 15000 * (v ^ 7 * √M) + e7Impl * √M := by
    have : √M * (15000 * v ^ 7 + e7Impl) = 15000 * (v ^ 7 * √M) + e7Impl * √M := by ring
    linarith
  have hValuationEqOne_2 : v ^ 6 ≤ (1 / 100) ^ 6 := pow_le_pow_left₀ hv0Impl.le hv1 6
  have hMvPolynomialIdentity_29 : 32000 * v ^ 7 ≤ v := by
    have e1 : 32000 * v ^ 7 = v * (32000 * v ^ 6) := by ring
    have e2 : 32000 * v ^ 6 ≤ 1 := by norm_num at hValuationEqOne_2 ⊢; linarith
    rw [e1]
    calc v * (32000 * v ^ 6) ≤ v * 1 := mul_le_mul_of_nonneg_left e2 hv0Impl.le
      _ = v := mul_one v
  have hSqrtEqSqrtNonneg_2 : 0 ≤ √M := by linarith
  have k2Impl : o ≤ o * √M := le_mul_of_one_le_right ho hOneLeSM
  have k3 : v ^ 7 ≤ v ^ 7 * √M := le_mul_of_one_le_right hPowEqPowNonneg_17 hOneLeSM
  have k4 : 32000 * (v ^ 7 * √M) ≤ e7Impl * √M := by
    have : 32000 * (v ^ 7 * √M) = (32000 * v ^ 7) * √M := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hMvPolynomialIdentity_29.trans hLe_56) hSqrtEqSqrtNonneg_2
  have k5 : 0 ≤ δ' * √M := mul_nonneg hLe_2 hSqrtEqSqrtNonneg_2
  have k6 : 0 ≤ e7Impl * √M := mul_nonneg (le_trans hv0Impl.le hLe_56) hSqrtEqSqrtNonneg_2
  have frameInProof_6 : 0 ≤ o * √M := mul_nonneg ho hSqrtEqSqrtNonneg_2
  have eL : 3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 * q) +
      2 * (3 * ((2 * o₁ + 22 * q) * Gc) + √Gc * X) =
      12 * (δ' * √M) + 60 * o + 72 * (Gc * o₁) + 300 * q + 132 * (Gc * q) + 2 * (√Gc * X) := by ring
  have eRImpl : 100 * (δ' + o + e7Impl) * √M = 100 * (δ' * √M) + 100 * (o * √M) + 100 * (e7Impl * √M) := by ring
  rw [eL, eRImpl]
  linarith

theorem topBound_6 : ∀ c₀ ce : ℕ, ∃ C₁ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 1 ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T →
    (sc.T ^ ce)⁻¹ ≤ sc.e →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl hMap : ℕ), kl ≤ i₀ → i₀ + hMap ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → hMap = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), 𝓔.Nonempty → Function.Injective (matrixInProof_47 𝓔 N) →
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) (FamilyOperations.distDistBound (5 * m : ℝ≥0) id (mulNotMemNonunits 𝓔 N ϖ R)) (ResidueFamilyEstimates.oneInProof sc 6) →
      FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : ArtinLSeriesCarrier_2 G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : SpecAlgebraicClosureCarrier → FamImpl w (∀ α, ZMod (q α))) (ρ : SpecAlgebraicClosureCarrier → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, FamilyOperations.distLeAdd (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (zMod_51 𝓔 N) (x v)
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound (ρ v : ℝ≥0) id (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (δ' * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m)))) →
      Le (zMod_51 𝓔 N) (famInProof_3 ϖ Rx x)
        (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound ((5 * m : ℝ≥0) + sumInProof_4 fun v => (ρ v : ℝ≥0)) id (mulNotMemNonunits (w := w) 𝓔 N ϖ R))
        (C₁ * (δ' + o + ResidueFamilyEstimates.oneInProof sc 7) * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m))) := by
  intro c₀ ce
  refine ⟨100, ?_⟩
  intro C c hMaxEqLeMaxRight_3 hc w sc g invLeInv hStepIdentity_2 hce hExpLeMul_5 hPowEqPowLePowRight hByIdentity ε Θ m κ hε hSubMemPow hη hκ hm hmn hMBound_6 hLe_51 hLe_78 hY hΘ realInProof_72
    hPowBound_3 ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ hLogIdentity_39 hKlEqLog N _ hN hLogBound_38 𝓔 toNatInProof_18 hinj heightLeFinrank R hR1 hR2Impl valuationAlgebraMap_5 hmodImpl G _ _ _ q _ x ρ
    δ' S Λ e hG hS hΛ hρ hq hx Rx o hxR hle
  set M : ℕ := Fintype.card (ArtinLSeriesCarrier_2 G κ m) with hMdefImpl
  obtain ⟨hValueNeZero_16, hByIdentity_51⟩ := powPos_20 invLeInv hϖ
  have ht : (0 : ℝ≥0) < ϖ := by exact_mod_cast hValueNeZero_16
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by decide, fun v => by simp⟩
  have hk : 0 < 3 := by norm_num
  have hHidealIdentity : (ϖ : ℝ) * Θ ^ 8 ≤ R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hMaxEqLeMaxRight_3) hValueNeZero_16.le).trans hR1
  obtain ⟨hENNRealBound, hVolumeIdentity_2, hIP⟩ := coeffConditionFam_7 (w := w) (sc := sc) hc (by omega) hε hSubMemPow hκ hm hMBound_6 hLe_51 hΘ realInProof_72 hPowBound_3 hN hLogBound_38
    hinj heightLeFinrank hValueNeZero_16 hHidealIdentity
  set o₁ : ℝ := 8 * Θ * (sc.T ^ 10)⁻¹ with ho₁
  set z : Fin 3 → FamImpl w (CoeffEvalCondition 𝓔 N) := fun i =>
    FamilyOperations.distDistBound ((artinLSeries_69 (artinLSeriesFilter_2 i) * ρ (artinLSeriesFilter_2 i) : ℕ) : ℝ≥0) id
      (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N))) with hz
  have hFamSmul : ∀ i : Fin 3, FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i))
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound (ρ (artinLSeriesFilter_2 i) : ℝ≥0) id (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N))) =
      FamImpl.productSubmodules fun _ : G => z i := by
    intro i
    have hc' : padicIntDistinct (artinLSeriesFilter_2 i) * (ρ (artinLSeriesFilter_2 i) : ℝ≥0) = ((artinLSeries_69 (artinLSeriesFilter_2 i) * ρ (artinLSeriesFilter_2 i) : ℕ) : ℝ≥0) := by
      rw [artinLSeriesIdentity_10]; push_cast; ring
    rw [famIdentity_22]
    congr 1
    funext _
    rw [ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.famIdentity_8, hc']
  have hLe_106 : ∀ i : Fin 3, ((artinLSeries_69 (artinLSeriesFilter_2 i) * ρ (artinLSeriesFilter_2 i) : ℕ) : ℝ) ≤ 4 * Θ := by
    intro i
    push_cast
    exact mul_le_mul (by exact_mod_cast artinLSeriesBound_3 _) (hρ _) (by positivity) (by norm_num)
  have hzI : ∀ i, FamilyOperations.CoeffCondition_3 (z i) (R / ϖ) o₁ := fun i => hVolumeIdentity_2 _ _ (hLe_106 i)
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hValueNonneg_85 : 0 ≤ o₁ := mul_nonneg (mul_nonneg (by norm_num) hFrameIdentity_4) (inv_nonneg.mpr (pow_nonneg hT0Impl.le _))
  have hLtOfLtOfLeIdentity_5 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hMPos : 0 < M := Fintype.card_pos_iff.mpr ⟨((Classical.arbitrary G, ⟨0, hLtOfLtOfLeIdentity_5⟩), 0)⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMPos
  have hOneLeSM : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have : Nonempty 𝓔 := toNatInProof_18.to_subtype
  obtain ⟨E, -, -, hE, -⟩ := finsuppIdentity ((∀ α, ZMod (q α)) × (G → CoeffEvalCondition 𝓔 N)) ∅
  have hValueNonneg_5 : 0 ≤ δ' := by
    have h := dist_nonneg.trans ((hle none).2 (fun ω => (E ω).1) (fun ω => (E ω).2) hE)
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hOneLeSM
    linarith
  have hONonneg_2 : 0 ≤ o := by
    have hEImpl : IsUniformLocal (pairVariables (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
    obtain ⟨u, -, hd⟩ := hxR none (fun ω => (E ω).1) (indepIff.mp hEImpl).1
    exact dist_nonneg.trans hd
  have hyI : ∀ i : Fin 3, FamilyOperations.CoeffCondition_3 (FamImpl.productSubmodules fun _ : G => z i) (((Fintype.card G * R : ℕ) : ℝ) / ϖ)
      (Fintype.card G * o₁) := by
    intro i
    refine coeffCondition_4 (coeffConditionFam_6 fun _ => hzI i) (le_of_eq ?_) le_rfl
    push_cast
    ring
  have hA : ∀ i : Fin 3, Le (zMod_51 𝓔 N) (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (x (artinLSeriesFilter_2 i)))
      (FamImpl.productSubmodules fun _ : G => z i) (4 * (δ' * √(M : ℝ))) := by
    intro i
    rw [← hFamSmul i]
    exact FamilyOperations.actInProof (FamilyOperations.actSmul (hle _) _)
      (mul_le_mul_of_nonneg_right (rpowNonnegLe _) (mul_nonneg hValueNonneg_5 hOneLeSM.le))
  have hG0Impl : (0 : ℝ) ≤ Fintype.card G * o₁ := mul_nonneg (Nat.cast_nonneg _) hValueNonneg_85
  have hActIdentity_4 := FamilyOperations.actInProof_7 injectiveInProof_2 hptImpl hk ht (R := Rx) (R' := Fintype.card G * R)
    (ξ := fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (x (artinLSeriesFilter_2 i))) (y := fun i => FamImpl.productSubmodules fun _ : G => z i)
    (o := o + Fintype.card G * o₁) hA
    (fun i => coeffCondition_4 (hxR _) le_rfl (by linarith)) (fun i => coeffCondition_4 (hyI i) le_rfl (by linarith))
  have hD := FamilyOperations.actSmul hActIdentity_4 3
  have E1Impl := FamilyOperations.famGt injectiveInProof_2 hptImpl hk ht (σ := G) (R := Fintype.card G * R) (R' := R) le_rfl
    (fun i (_ : G) => z i) (o := o₁) (fun i _ => hzI i)
  have hAlgebraMapIdentity_81 := FamilyOperations.CondSuccCondition.smul 3 E1Impl
  rw [famIdentity_22] at hAlgebraMapIdentity_81
  have placeInProof_3 := ArtinLSeries.ShiftedCoefficientFamilies.subInProof_123 injectiveInProof_2 hptImpl hk ht (R := R) (R₀ := R)
    (fun i => artinLSeries_69 (artinLSeriesFilter_2 i) * ρ (artinLSeriesFilter_2 i))
    (fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N)))
    (o := o₁) (fun i => hENNRealBound _) (fun i => hVolumeIdentity_2 _ _ (hLe_106 i)) hIP
  have MatrixMulApplyCondition := FamilyOperations.CondSuccCondition.smul 3 placeInProof_3
  rw [ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.famIdentity_8] at MatrixMulApplyCondition
  have h3 : (3 : ℝ≥0) * (((∑ v : Fin 3, artinLSeries_69 (artinLSeriesFilter_2 v) * ρ (artinLSeriesFilter_2 v) : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) =
      sumInProof_4 fun v => (ρ v : ℝ≥0) := by
    rw [sumIdentity_446]
    push_cast
    field_simp
  rw [h3] at MatrixMulApplyCondition
  have subalgebraInProof_29 := FamilyOperations.CondSuccCondition.distDistBound (sumInProof_4 fun v => (ρ v : ℝ≥0)) id valuationAlgebraMap_5
  rw [ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.addIdentity_335] at subalgebraInProof_29
  have E2 := ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.valuationStrictBound_3 MatrixMulApplyCondition subalgebraInProof_29
  have E3 := FamilyOperations.CondSuccCondition.productSubmodules (σ := G) (fun _ : G => E2)
  have E := ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.valuationStrictBound_3 hAlgebraMapIdentity_81 E3
  have hF := FamilyOperations.actInProof_2 hD E
  refine FamilyOperations.actInProof hF ?_
  obtain ⟨hValueNonneg_40, hLe_77, hLe_56⟩ := powBoundInProof_221 sc
  have hLeSelfPowIdentity_2 : Θ ≤ sc.T := (le_self_pow₀ (by linarith) (by omega)).trans hPowBound_3
  have hGLeMul : (Fintype.card G : ℝ) ≤ M := by
    have : Fintype.card G ≤ M := by
      rw [hMdefImpl, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hLtOfLtOfLeIdentity_5 (Nat.succ_pos m))
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ ∑ v : Fin 3, ((artinLSeries_69 (artinLSeriesFilter_2 v) * ρ (artinLSeriesFilter_2 v) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : ∑ v : Fin 3, ((artinLSeries_69 (artinLSeriesFilter_2 v) * ρ (artinLSeriesFilter_2 v) : ℕ) : ℝ) ≤ 12 * Θ := by
    rw [Fin.sum_univ_three]
    linarith [hLe_106 0, hLe_106 1, hLe_106 2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_ofNat, Nat.cast_ofNat]
  exact sqrtBound_3 sc.tEqLeSelfPowLe hFrameIdentity_4 hLeSelfPowIdentity_2 hM1 hGLeMul (Nat.cast_nonneg _) hG hS0 hS hValueNeZero_16 hByIdentity_51 hValueNonneg_5 hONonneg_2 rfl hValueNonneg_40 hLe_77 hLe_56

end SqrtMulMulNegOfNegOfPosTheory

end ArtinLSeries.CoefficientNets
