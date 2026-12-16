module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.AddIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.Frame
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IndicatorApplyHanti
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MulEqRange
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SumMemRange
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IntegralIdentityEqDist
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem index (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n m F : ℕ) (f : ι → MvPolynomialSubringCondition L) (Λ : ℝ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ n → n ≤ m → F ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ a τ j, f a τ j ≤ n) → (∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.intermediateFieldAlgebraicClosure) →
      (∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0) →
      (∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.logInProof_8 x = E.logInProof_8 y → x = y) →
      (∀ V, E.univRange (artinLSeriesLocalResolutionData_3 f) V ≤ F) → (∀ a τ j, f a τ j ≠ 0 → E.expInProof_12 (j + 1) ≤ Λ) →
      (F : ℝ) * Λ / E.P ≤ E.A → 0 ≤ Λ →
      ∃ σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ, (∀ V j, 0 ≤ σ V j) ∧ (∀ V j, σ V j ≤ F * Λ / E.P) ∧
        MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (E.logToNNReal σ F)) ∧ E.NeZeroSubmoduleCondition m F (E.Z ^ k)⁻¹ (E.coneAckMembershipNe (E.logToNNReal σ F)) ∧
        ∀ (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q), IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * F) q →
          (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
          (E.A : ℝ) * rangeIoi_6 m (E.coneAckMembershipNe (E.logToNNReal σ F)) + E.CardZModCondition (artinLSeriesLocalResolutionData_3 f) -
              (Real.sqrt E.N₁)⁻¹ * ∑ a, ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
                radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f a τ j))) q X) * radius (E.icoInProof (σ (E.logInProof_8 (τ, j))) F X) -
              E.g.β * (E.Z ^ k)⁻¹ ≤
            ∑ a, E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f a)) q X) (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal σ F)) q X)) := by
  intro κ k
  obtain ⟨matrixInProof_11, hR⟩ := localResolutionDataSubring_4 hH k
  obtain ⟨countablePolynomial, hP⟩ := sumMemRange_7 hH (k + κ + 4)
  obtain ⟨cS, hS⟩ := integralIdentityEqDist hH (k + κ + 4)
  obtain ⟨cN, hN⟩ := integralIdentityEqDist_4 (L := L)
  refine ⟨max (max matrixInProof_11 countablePolynomial) (max cS (max cN (k + 4))), ?_⟩
  intro E hE ι _ _ n m F f Λ hcard hn hnm monicInProof_34 realInProof_34 hmn hDepPos_3 hbelow hdisj honeImpl topInProof_65 hupImpl hbEq hΛ
  classical
  have h : E.NLeMDepthLeDisjointNLeMData f n m F Λ :=
    ⟨hn, hnm, monicInProof_34, realInProof_34, hmn, hDepPos_3, hbelow, hdisj, honeImpl, topInProof_65, hupImpl, hbEq, hΛ⟩
  have hR' := hR E (hE.mono (le_max_of_le_left (le_max_left _ _))) f n m F Λ h
  have hu : (100 : ℝ) ≤ E.Z := E.hZBound
  have hu0 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hT : E.Z ^ (k + 4) ≤ E.sc.T :=
    (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).2.1
  have hmem : ∀ τ j, j < E.intermediateFieldAlgebraicClosure → E.logInProof_8 (τ, j) ∈ E.kernelInProof := by
    intro τ j hj
    unfold kernelInProof
    exact Finset.mem_image.2 ⟨(τ, j), by simp [hj], rfl⟩
  let σ' : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ := fun V => if V ∈ E.kernelInProof then E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V else 0
  have hNNRealIdentity_12 : ∀ V j, 0 ≤ σ' V j := by
    intro V j
    by_cases hV : V ∈ E.kernelInProof
    · simp only [σ', if_pos hV]
      exact LocalImpl.StarCondition.matrixGtNonneg (fun i _ => E.valueNonneg_275 _ V i) j
    · simp only [σ', if_neg hV, Pi.zero_apply, le_refl]
  have hCardEqBy_32 : ∀ V j, σ' V j ≤ F * Λ / E.P := by
    intro V j
    by_cases hV : V ∈ E.kernelInProof
    · simp only [σ', if_pos hV]
      exact E.mulBoundInProof_46 h hV j
    · simp only [σ', if_neg hV, Pi.zero_apply]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ) (Nat.cast_nonneg _)
  have intermediateFieldAdjoin_53 : E.logToNNReal σ' F = E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F := by
    funext τ j l
    unfold logToNNReal
    by_cases h1 : j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ l < F
    · have hV : (τ, j) ∈ E.kernelInProof := by
        have := hmem τ j h1.1
        rwa [h1.2.1] at this
      simp only [if_pos h1, σ', if_pos hV]
    · simp only [if_neg h1]
  refine ⟨σ', hNNRealIdentity_12, hCardEqBy_32, intermediateFieldAdjoin_53 ▸ hR'.1, intermediateFieldAdjoin_53 ▸ hR'.2, ?_⟩
  intro q _ X hadm leMaxOfLeRight hq hX
  rw [intermediateFieldAdjoin_53]
  have hPowLeJ_5 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f a τ j))) q X) * radius (E.icoInProof (σ' (E.logInProof_8 (τ, j))) F X) =
        ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f a τ j))) q X) *
          radius (E.icoInProof (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, j))) F X) := by
    intro a
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [σ', if_pos (hmem τ j (Finset.mem_range.1 hj))]
  simp only [hPowLeJ_5]
  set Θ := E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F with hΘ
  set n0 := E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe Θ) q X) with hn0Impl
  have hLeTransIdentity_88 : E.MatrixPosCardBitsData m (E.coneAckMembershipNe Θ) q := ⟨le_trans hn hnm, hmn, realInProof_34, hR'.1, hadm⟩
  obtain ⟨hvol, hdist⟩ := hN E (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    m q (E.coneAckMembershipNe Θ) X hLeTransIdentity_88 hX
  have hCardBound_12 : E.NumberFieldCloseLogHeightSetupData m F q := E.oneLeIffNeZeroNeZero leMaxOfLeRight
  have hmapSpan : (F : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F : ℝ) ≤ m := by exact_mod_cast monicInProof_34
    have h2 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set x := E.g.β * (E.Z ^ (k + κ + 4))⁻¹ with hx
  have hAevalIdentity_7 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f a τ j))) q X) n0 - x ≤ E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f a)) q X) n0 := by
    intro a
    exact hS E (hE.mono (le_max_of_le_right (le_max_left _ _))) m F q (f a) X n0 (le_trans hn hnm) hmapSpan
      (fun τ j => le_trans (hDepPos_3 a τ j) hnm) (honeImpl a)
      (fun V => le_trans (E.unfoldSumLeSumLe_2 (fun τ j =>
        Finset.single_le_sum (f := fun b => f b τ j) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)) V)
        (topInProof_65 V))
      (E.idealInclusion_3 (f a) (fun τ j => le_trans (hDepPos_3 a τ j) hnm) (le_trans hn hnm) hmn realInProof_34 hadm)
      hCardBound_12 hX hvol hdist
  have hpiece : ∀ a τ j, E.localResolutionData_2 * ∑ l ∈ Finset.range (f a τ j),
        E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, j)) (E.artinLSeriesLocalResolutionData_6 j) l -
      (Real.sqrt E.N₁)⁻¹ * (radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f a τ j))) q X) *
        radius (E.icoInProof (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, j))) F X)) - x ≤
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f a τ j))) q X) n0 := by
    intro a τ j
    by_cases hz : f a τ j = 0
    · rw [hz, E.idealInclusionEqZero_5, E.valueEqZero_596, E.valueEqZero_627]
      have : 0 < x := by positivity
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      linarith
    · have := hP E (hE.mono (le_max_of_le_left (le_max_right _ _))) f n m F Λ q X a τ j h hz hadm leMaxOfLeRight hq hX
      rw [← mul_assoc]
      exact this
  have hInrMembership := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range E.intermediateFieldAlgebraicClosure) => hpiece a τ j
  have hsum2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hAevalIdentity_7 a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at hInrMembership hsum2
  have hreg := E.rangeIdentity_142 h (fun V k l => E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) V k l)
  have hst := E.rangeBound_62 (artinLSeriesLocalResolutionData_3 f) topInProof_65
  have hENNRealGt := E.mulEqRange σ' monicInProof_34 hNNRealIdentity_12 (fun V j => le_trans (hCardEqBy_32 V j) hbEq)
  rw [intermediateFieldAdjoin_53] at hENNRealGt
  have hENNRealGt_2 : ∑ V ∈ E.kernelInProof, E.localResolutionData_2 * ∑ j ∈ Finset.range F, σ' V j =
      E.localResolutionData_2 * ∑ V ∈ E.kernelInProof, ∑ j ∈ Finset.range F, E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [σ', if_pos hV]
  rw [hENNRealGt_2] at hENNRealGt
  obtain ⟨hc1, hc2Impl, hAlgebraMapNeZero, hl1Impl⟩ := E.cardBound_146 (ι := ι) κ hcard
  have key : ∀ (y : ℝ) (κ' j : ℕ), 0 ≤ y → y ≤ E.Z ^ κ' → y * (E.Z ^ (j + κ'))⁻¹ ≤ (E.Z ^ j)⁻¹ := by
    intro y κ' j hy0 hy
    rw [pow_add, mul_inv]
    calc y * ((E.Z ^ j)⁻¹ * (E.Z ^ κ')⁻¹) = (E.Z ^ j)⁻¹ * (y * (E.Z ^ κ')⁻¹) := by ring
      _ ≤ (E.Z ^ j)⁻¹ * 1 := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact hy
      _ = (E.Z ^ j)⁻¹ := mul_one _
  have e1 : (Fintype.card ι : ℝ) * x ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have hc : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 2) := le_trans hcard (pow_le_pow_right₀ (by linarith) (by omega))
    have := key _ (κ + 2) (k + 2) (Nat.cast_nonneg _) hc
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)
        = E.g.β * ((Fintype.card ι : ℝ) * (E.Z ^ (k + κ + 4))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have e2 : (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.intermediateFieldAlgebraicClosure : ℝ) * x)) ≤
      E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have := key _ (κ + 2) (k + 2) (by positivity) hc1
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.intermediateFieldAlgebraicClosure : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)))
        = E.g.β * ((Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.intermediateFieldAlgebraicClosure * (E.Z ^ (k + κ + 4))⁻¹) := by
          ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have frameInProof_2 : ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ) ≤ E.Z ^ 3 := by
    calc ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ) ≤ ∑ _V ∈ E.kernelInProof, (F : ℝ) :=
          Finset.sum_le_sum fun V _ => by exact_mod_cast topInProof_65 V
      _ = (E.kernelInProof.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ E.Z ^ 2 * E.Z := by
          have h1 : (F : ℝ) ≤ E.Z := le_trans (by exact_mod_cast monicInProof_34) realInProof_34
          exact mul_le_mul hc2Impl h1 (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ 3 := by ring
  have e3Impl : E.localResolutionData_2 * (E.g.β / E.sc.T * ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hT0Impl : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hT
    have hs0 : 0 ≤ ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : E.g.β / E.sc.T * ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
      have h2 : E.g.β / E.sc.T ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
      have h3 := key (∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ)) 3 (k + 1) hs0 frameInProof_2
      rw [show k + 1 + 3 = k + 4 by ring] at h3
      calc E.g.β / E.sc.T * ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ)
          ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ * ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hs0
        _ = E.g.β * ((∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ)) * (E.Z ^ (k + 4))⁻¹) := by ring
        _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
    have h4 : 0 ≤ E.g.β / E.sc.T * ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ) := by positivity
    calc E.localResolutionData_2 * (E.g.β / E.sc.T * ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ))
        ≤ 1 * (E.g.β / E.sc.T * ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ)) :=
          mul_le_mul_of_nonneg_right hl1Impl h4
      _ = E.g.β / E.sc.T * ∑ V ∈ E.kernelInProof, (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ) := one_mul _
      _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := h1
  have e4 : 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 1 := by rw [pow_one]; linarith
    have h1 := key 2 1 (k + 1) (by norm_num) hZ2
    rw [show k + 1 + 1 = k + 2 by ring] at h1
    have h3 : 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
      have h5 : (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ / 2 := by
        have := key 2 1 k (by norm_num) hZ2
        linarith
      have h6Impl : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by linarith
      linarith
    calc 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹
        = E.g.β * (2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
  rw [hreg] at hInrMembership
  linarith

end ArtinLSeries.LocalResolutionData

end
