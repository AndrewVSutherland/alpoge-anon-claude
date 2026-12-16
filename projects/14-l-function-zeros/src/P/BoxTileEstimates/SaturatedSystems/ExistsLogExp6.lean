module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp7
public import P.BoxTileEstimates.SaturatedSystems.ILtIcc
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
public import P.BoxTileEstimates.SaturatedSystems.ToFunInvFun
public import P.BoxTileEstimates.SaturatedSystems.ConeLePow
public import P.BoxTileEstimates.SaturatedSystems.LogBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.RpowNegRpowPosOfPosTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

private theorem powBoundInProof_437 {sc : UltrafilterTendstoAtTopRepData} {Θ : ℝ} {c : ℕ} (A : ℕ) (hΘ : 1 ≤ Θ) (hc : 729 * (2 * A + 6) ≤ c)
    (hPowLeT : Θ ^ c ≤ sc.T) : ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) := by
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have h1 : Θ ^ (729 * (2 * A + 6)) ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans hPowLeT
  have h2 : Θ ^ ((2 * A + 6 : ℕ) : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
    have e : Θ ^ ((2 * A + 6 : ℕ) : ℝ) = (Θ ^ (729 * (2 * A + 6))) ^ ((1 / 3 : ℝ) ^ 6) := by
      rw [← Real.rpow_natCast Θ (729 * (2 * A + 6)), ← Real.rpow_mul hFrameIdentity_4.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  unfold ResidueFamilyEstimates.oneInProof
  rw [Real.rpow_neg hT0Impl.le, Real.rpow_neg hFrameIdentity_4.le]
  exact inv_anti₀ (by positivity) h2

private theorem sqrtBound_23 {Θ G δ : ℝ} (A : ℕ) (hΘ : 100 ≤ Θ) (hG : G ≤ 72 * Θ ^ 4) (hValueNonneg : 0 ≤ δ)
    (hδ : δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ))) : √(4 * δ * √G) ≤ Θ ^ (-(A : ℝ)) := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hsG : √G ≤ 9 * Θ ^ 2 := by
    calc √G ≤ √((9 * Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg hFrameIdentity_4.le 4])
      _ = 9 * Θ ^ 2 := Real.sqrt_sq (by positivity)
  have hu : Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) = (Θ ^ (-(A : ℝ))) ^ 2 * (Θ ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast (Θ ^ (-(A : ℝ))) 2, ← Real.rpow_mul hFrameIdentity_4.le, ← Real.rpow_natCast Θ 6,
      ← Real.rpow_neg hFrameIdentity_4.le, ← Real.rpow_add hFrameIdentity_4]
    congr 1
    push_cast
    ring
  set u := Θ ^ (-(A : ℝ)) with hudef
  have hu0 : 0 < u := Real.rpow_pos_of_pos hFrameIdentity_4 _
  have hLe_2 : δ ≤ u ^ 2 * (Θ ^ 6)⁻¹ := by rw [← hu]; exact hδ
  have key : 4 * δ * √G ≤ u ^ 2 := by
    have h1 : 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) :=
      mul_le_mul (by linarith) hsG (Real.sqrt_nonneg _) (by positivity)
    have hTBound_3 : 10000 ≤ Θ ^ 2 := by nlinarith
    have hPowEqPowPos_2 : 36 ≤ Θ ^ 4 := by nlinarith
    have h2 : 36 * Θ ^ 2 ≤ Θ ^ 6 := by
      calc 36 * Θ ^ 2 ≤ Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_right hPowEqPowPos_2 (by positivity)
        _ = Θ ^ 6 := by ring
    have h3 : 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := by
      field_simp
      ring
    have h4 : (36 * Θ ^ 2) / Θ ^ 6 ≤ 1 := (div_le_one (by positivity)).2 h2
    calc 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) := h1
      _ = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := h3
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = u ^ 2 := mul_one _
  calc √(4 * δ * √G) ≤ √(u ^ 2) := Real.sqrt_le_sqrt key
    _ = u := Real.sqrt_sq hu0.le

theorem existsLogExp_5 (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.EvalGtNcardCondition (Θ ^ (-(A : ℝ))) fun P =>
        DistSubmoduleCondition (Θ ^ (-(A : ℝ))) (coreInProof_17 (w := w) sc.n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P)
          (fun E => coreInProof sc.n ϖ (r - k) k g f P (submoduleZMod_63 k (r - k) E)) := by
  obtain ⟨c₁, h₁⟩ := existsLogExp_10 hTS hdropHyp
  obtain ⟨c₂, h₂⟩ := iLtIcc
  refine ⟨max c₁ c₂, fun ce hce A => ?_⟩
  obtain ⟨C, c₃, h₃⟩ := h₁ ce ((le_max_left _ _).trans hce) (2 * A + 6)
  refine ⟨C, max (max c₃ c₂) (max 2 (729 * (2 * A + 6))), ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn realInProof_61 hmarkedImpl hPowLeT logInProof_151 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : (1 : ℝ) ≤ sc.G := (one_le_pow₀ logInProof_149).trans hG
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hc₃ : c₃ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc2Impl : 2 ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCNotMemAdjoin : 729 * (2 * A + 6) ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have mG : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → (g.β * sc.T) ^ c' ≤ sc.G :=
    fun c' h => (pow_le_pow_right₀ logInProof_149 h).trans hG
  have hSubsetAdjoinIdentity_3 : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → sc.G ^ c' ≤ sc.ω.Λ :=
    fun c' h => (pow_le_pow_right₀ hG1Impl h).trans hΛ
  have mΘ : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ hOneStrictBound_2 h).trans hPowLeT
  have matrixInProof_60 : ∀ c', c' ≤ max c₁ c₂ → ParWidthFactorialBoundTestData c' sc g := fun c' h =>
    ⟨⟨le_trans hR.1.1 (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof h)), hR.1.2⟩, SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hR.2 coefficientNormInProof h⟩
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by omega)) hPowLeT
  obtain ⟨hNBound_8, hValueNeZero_16, hP⟩ := RestrictLeSelfMeasurableConstTheory.logBound_379 w.fueterPolyaConjectureStatement hc2Impl hW realInProof_61 hPowBound_3 logInProof_151 hK hϖ hf ht
  generalize hm : r - k = m
  have hmkImpl : m + k = r := by omega
  obtain ⟨δ, kl, hValueNonneg, hMvPolynomialDistinct, parInProof_21⟩ : ∃ δ : ℝ, ∃ kl : ℕ, 0 ≤ δ ∧ δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) ∧
      sc.ω.EvalGtNcardCondition δ fun P => DistSubmoduleCondition δ (coreInProof sc.n ϖ m k g f P)
        (coreInProof_21 (w := w) r m k sc.n g i₀ kl ⌈Real.log 2 / g.η⌉₊ P) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      obtain rfl : k = r := by omega
      exact ⟨ResidueFamilyEstimates.oneInProof sc 6, 0, Real.rpow_nonneg hT0Impl.le _, powBoundInProof_437 A hOneStrictBound_2 hCNotMemAdjoin hPowLeT,
        h₂ w sc g (matrixInProof_60 c₂ (le_max_right _ _)) (mG c₂ hc₂) hT (hSubsetAdjoinIdentity_3 c₂ hc₂) Θ _ h1 hrn realInProof_61 hmarkedImpl (mΘ c₂ hc₂) logInProof_151 hβ hη
          ϖ i₀ hK hϖ f hf ht i₀ 0 ⌈Real.log 2 / g.η⌉₊⟩
    · exact ⟨Θ ^ (-((2 * A + 6 : ℕ) : ℝ)), ⌈C * Real.log Θ / g.η⌉₊, Real.rpow_nonneg (by linarith) _, le_rfl,
        h₃ w sc g (matrixInProof_60 c₁ (le_max_left _ _)) (SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof hc₃) (mG c₃ hc₃) hT (hSubsetAdjoinIdentity_3 c₃ hc₃) he Θ r m k hpos
          hmkImpl hrn realInProof_61 hmarkedImpl (mΘ c₃ hc₃) logInProof_151 hβ hη ϖ i₀ hC hK hϖ f hf ht⟩
  have hPowIdentity_311 : ∀ P ∈ sc.ω.S, coneInProof_3 (P : ℕ) sc.n (IsSaturatedImpl.polynomialInProof_3 r m k (rangeInProof_7 g f)) (IsSaturatedImpl.polynomialInProof_3 r m k (rangeInProof_7 g f)) ≤
      72 * Θ ^ 4 := by
    intro P errInProof_14
    obtain ⟨-, hB, -⟩ := hP P errInProof_14
    refine (RestrictLeSelfMeasurableConstTheory.coneLePow_2 hB hmkImpl).trans ?_
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have e1 : ((r : ℝ) + 1) * sc.n ≤ (2 * Θ) * Θ := mul_le_mul (by linarith) hNBound_8 hn0Impl (by linarith)
    have e2 : (6 * (r : ℝ)) ^ 2 ≤ (6 * Θ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((r : ℝ) + 1) * sc.n * (6 * r) ^ 2 ≤ (2 * Θ) * Θ * (6 * Θ) ^ 2 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 72 * Θ ^ 4 := by ring
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition at parInProof_21 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P)
    (parInProof_21.trans (hMvPolynomialDistinct.trans (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by push_cast; linarith))))
  intro P hSubringGtMvPolynomial
  simp only [Finset.mem_filter] at hSubringGtMvPolynomial ⊢
  refine ⟨hSubringGtMvPolynomial.1, fun hQ => hSubringGtMvPolynomial.2 ?_⟩
  obtain ⟨asIdealInProof_4, hB, hAddBound_17⟩ := hP P hSubringGtMvPolynomial.1
  have hA := RestrictLeSelfMeasurableConstTheory.isSaturatedPolynomial_2 (w := w) hmkImpl hrn (sc.ω.naturalInProof P hSubringGtMvPolynomial.1) asIdealInProof_4 sc.nBound hValueNeZero_16 hB hAddBound_17 hValueNonneg hQ
  exact fun E E' hu => (hA E E' hu).trans (sqrtBound_23 A hmarkedImpl (hPowIdentity_311 P hSubringGtMvPolynomial.1) hValueNonneg hMvPolynomialDistinct)

end ArtinLSeries.FullImpl.RpowNegRpowPosOfPosTheory_2
