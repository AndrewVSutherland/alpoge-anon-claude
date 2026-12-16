module
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RampProfiles.SideLePow
public import P.ResidueBoxFamilies.BoxSideParameters.SideN
public import P.ResidueBoxFamilies.BoxSideParameters.SideIdentity
public import P.ResidueBoxFamilies.BoxSideParameters.ExistsCardLog
public import P.ResidueBoxFamilies.BoxSideParameters.ExistsNCard
public import P.ResidueBoxFamilies.BoxSideParameters.ExistsEm
public import P.ResidueBoxFamilies.BoxSideParameters.SubmoduleLeSqrt
public import P.ResidueBoxFamilies.BoxSideParameters.ToFunInvFun
public import P.ResidueBoxFamilies.BoxSideParameters.MulBound
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity2
public import P.ResidueBoxFamilies.BoxSideParameters.ExistsSideCard
public import P.ResidueBoxFamilies.BoxSideParameters.PowBound
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixMatrixLeCard
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles.CeilNonnegPowLeTheory

open Classical

set_option maxHeartbeats 800000 in
theorem mulNonneg_8 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce →
    ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∃ c : ℕ,
    ∀ (c' : ℕ) (subringMvPolynomial_2 A₁ β B x η : ℝ) (n m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData)
      (h E ρ o ε U δ : ℝ),
    c ≤ c' → RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c' B x sc h → sc.n = n → 0 < β → β ≤ 1 / 500 → AddMonoidAlgebraCondition η f → ExpCondition_14 cp m η f →
    (∀ ℓ k, f ℓ k ≤ m) → e₀ ≤ side → 0 ≤ E → 0 ≤ ε → 0 ≤ δ → 0 ≤ o →
    SideEqNSideData C subringMvPolynomial_2 A A₁ cp c x η n m ⌊cp * m / 2⌋₊ (Fintype.card Λ) side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
      ⌊Real.log (x ^ (-A₁)) / η⌋ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 sc.T h sc.Y E ρ o ε U δ →
    ArtinLSeriesCondition_4 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : NeZeroMatrixToNNRealData w sc h η β ⌊cp * m / 2⌋₊ (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'')) (2 ^ eq₂) (2 ^ e₃)
        (matrixInProof_353 f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * matrixMatrix_8 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
          subringMvPolynomial_2 * h * Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (subringMvPolynomial_2 * ⌊cp * m / 2⌋₊ * Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (3 * sc.n * Real.log sc.Y) (U / 2) (subringMvPolynomial_2 * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''), NeZeroFamZModCellData w sc (2 ^ eq₂) ((matrixInProof_353 f α).of_applyInProof h η),
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) ∧
        CondSuccCondition S.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
          ((subringMvPolynomial_2 * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')))) := by
  obtain ⟨hScIdentity_24, hK⟩ := existsSideCard hH
  obtain ⟨hPowBound_159, hU⟩ := sideIdentity hH hT
  obtain ⟨hArtinLSeriesLog, hS⟩ := existsCardLog_2 hH
  obtain ⟨hSide_5, hM⟩ := existsNCard hH
  refine ⟨max (max hScIdentity_24 hPowBound_159) (max hArtinLSeriesLog hSide_5), fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK⟩ := hK ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce) cp hcp
  obtain ⟨C₂, hC₂, hU⟩ := hU ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨C₃, hValuePos_31, hS⟩ := hS ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨C₄, hValueNonneg_45, hM⟩ := hM ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _)), fun A hA => ?_⟩
  obtain ⟨c₁, hK⟩ := hK (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c₂, hU⟩ := hU (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_left _ _)) A hA
  obtain ⟨c₃, hS⟩ := hS (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c₄, hM⟩ := hM (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro c' subringMvPolynomial_2 A₁ β B x η n m Λ _ _ _ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' carrierInProof_14 hOneNeZero hOrder_17 nEq_2 w sc h E ρ o ε U δ
    hc' hSet hn hβ hAddBound_15 sizesInProof_7 sideInProof_9 hfm he₀ hE hε hδ ho hN psumInProof
  subst hn
  have hcomapImpl : (1 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hC0Impl : (0 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := by linarith
  have hx1 : 1 ≤ x := hN.hOneLeX
  have hTBound_2 : (100 : ℝ) ≤ sc.T := hN.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := hN.hPowLeH
  have hValueNonneg_21 : 0 < η := hN.sideInProof_4.subringMembershipIdentity
  have hOneBound_22 : η ≤ 1 / 10000 := hN.sideInProof_4.arithmeticPos
  have hLogBound_42 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcTImpl : (0 : ℝ) ≤ (max (max c₁ c₂) (max c₃ c₄) : ℕ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogBound_42
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := Real.rpow_nonneg hT0Impl _
  have hMaxEqArtinLSeries : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce (max (max c₁ c₂) (max c₃ c₄)) B x sc h := ArtinLSeries.CutOutInWeightImpl.PostCarrier.leTransMaxBound hx1 hc' hSet
  have hr1 : 1 ≤ ⌊cp * m / 2⌋₊ := hN.hRBound
  have hrm : ⌊cp * m / 2⌋₊ < m := hN.addBound_228
  have hmn : m ≤ sc.n := hN.natAbsLeSubgroup
  have hValueEqZero_19 : ExpCondition_2 η m (fun α : DerivationParCondition m ⌊cp * m / 2⌋₊ Λ => artinLSeries_20 f α) := expConditionGt_2 sideInProof_9 hfm
  have hKmemImpl : m ≤ ((Fin.last m : Fin (m + 1)) : ℕ) + ⌊cp * m / 2⌋₊ := by simp
  haveI hKneImpl : Nonempty (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ) := ⟨⟨(Classical.arbitrary Λ, Fin.last m), hKmemImpl⟩⟩
  have hN₀ : 1 ≤ N₀ := hN.hValuePos_11
  have hDetIdentityDistinct : Nonempty (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) := by
    obtain ⟨k⟩ := hKneImpl
    exact ⟨(k, ⟨0, hN₀⟩)⟩
  obtain ⟨S₁⟩ := hK (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_left _ _)) carrierInProof_14 B x w sc h η
    sc.n m ⌊cp * m / 2⌋₊ Λ f e₀ side N₀ κ E ρ o ε U δ hMaxEqArtinLSeries hx1 rfl
    (powLeLeTrans hN.sideInProof_4 rfl le_rfl (by simp [Fintype.card_prod]))
    (by have := hN.clog; have : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _; linarith)
    hN.spanIffMapMul hrm hmn sizesInProof_7 hfm hN.posCardLe hN.expBound_3 he₀ hN.hSideBound_2 hN.hPowLeSide_4 hN.hSideBound hE hN.depInProof_8 hN.hTotalDegreeLeN hε hN.cardDepLe
    ho hN.powBoundInProof_47 hδ hN.arithmeticAllDegreesFormLe hN.monotoneLe psumInProof
  have hCardIdentity_169 : Fintype.card ((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [Fintype.card_prod, Fintype.card_prod, cardIdentity_62 m _ Λ hrm, Fintype.card_fin, Fintype.card_fin]
  have hOrderOfEqCard : (Fintype.card ((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [hCardIdentity_169]; push_cast; ring
  have hX₁ : 0 ≤ X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε := by
    unfold X₁
    have h1 : 0 ≤ ε * (sc.n : ℝ) * ((side : ℝ) * Real.log 2) ^ 2 := by
      have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) sc.n); positivity
    exact mul_nonneg (mul_nonneg hC0Impl (by positivity)) (by nlinarith [sq_nonneg (sc.n : ℝ)])
  have hFieldEqPow := artinLSeriesLeCard (fun α : (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => MatrixInProof.matrixInProof_42 (artinLSeries_20 f α.1.1))
    (fun α j k => matrixLeOne_2 _ j k) hValueNonneg_21 hOneBound_22 m
  have hMatrixIdentity_170 : 0 ≤ ∑ α : (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α.1.1)) η m 0 (logInProof_3 η) :=
    Finset.sum_nonneg fun α _ => valueNonneg_26 _ hValueNonneg_21.le _ _ _
  have cardInProof_131 : (1 : ℝ) ≤ carrierInProof_14 := by linarith [hN.sideInProof_4.ge]
  have integerInProof_15 : (1 : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := le_trans (one_le_pow₀ cardInProof_131) hN.posCardLe
  have hCastSuccIdentity : ExpCondition_2 η m (fun α : (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => artinLSeries_20 f α.1.1) := by
    unfold ExpCondition_2 at hValueEqZero_19 ⊢
    exact ⟨fun α k => hValueEqZero_19.1 α.1.1 k, fun α k => hValueEqZero_19.2 α.1.1 k⟩
  have hSideEqMulNonneg_2 : (0 : ℝ) ≤ side * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hl2Impl
  obtain ⟨S₂⟩ := hU (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_left _ _)) hOneNeZero B x w sc h η m ⌊cp * m / 2⌋₊ (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) κ
    (fun α => artinLSeries_20 f α.1.1) (x ^ (-A₁)) side eq' e₁ _ _ _ _ _ _ (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)
    hMaxEqArtinLSeries hx1 (powLeLeTrans hN.sideInProof_2 rfl le_rfl hCardIdentity_169.le) hN.clog hN.hCBound hr1 hrm.le (by exact_mod_cast hmn)
    hCastSuccIdentity hDetIdentityDistinct (Real.rpow_pos_of_pos (by linarith) _) hN.hPowBound_62 hN.hPowBound_52 hN.hPowIdentity
    hN.side_eq hN.hEqLeSide hN.hSideBound_4 hN.hPowLeEq_3 hN.hPowLeEq hN.hPowBound_53 hN.hPowBound_46
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow cardInProof_131 hC0Impl) integerInProof_15) hN.R₁
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hMatrixIdentity_170) hSideEqMulNonneg_2)
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hX₁))
    (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFieldEqPow (by linarith : (0 : ℝ) ≤ h)) hSideEqMulNonneg_2
      have h2 := hN.D₁
      rw [hOrderOfEqCard] at h1 ⊢
      linarith)
    hX₁ le_rfl
    (by unfold sqrtInProof_7; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg hT0Impl _))
    hN.hSqrtLePow_7 (add_nonneg (mul_nonneg hC0Impl hε) hErrBound) hN.hArtinLSeriesLeOne (add_nonneg (mul_nonneg hC0Impl hδ) hErrBound) hN.hPowLeSide_3
    (by linarith [hN.monotoneLe]) S₁
  have hSqrtEqBy_7 : 0 ≤ sqrtInProof_7 N₀ κ sc.T o := by
    unfold sqrtInProof_7; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg hT0Impl _)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, Nat.cast_zero] at integerInProof_15; linarith
  have hHahnSeriesDistinct : Nonempty ((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) := by
    obtain ⟨g⟩ := hDetIdentityDistinct
    exact ⟨(g, ⟨0, hκ⟩)⟩
  have hSideIdentity_5 : (0 : ℝ) ≤ hOneNeZero := by linarith [hN.sideInProof_2.ge]
  have hCardIdentity_114 : Fintype.card (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, hCardIdentity_169, Fintype.card_fin]
  have hcard2 : (Fintype.card (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [hCardIdentity_114]; push_cast; ring
  have hMvPolynomialEval := artinLSeriesLeCard (fun α : ((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1) => matrixInProof_103 ⌊cp * m / 2⌋₊ (artinLSeries_20 f α.1.1.1) α.2)
    (fun α j k => (logInProof_37 hr1 (hValueEqZero_19.1 α.1.1.1) (logNonneg_16 hValueNonneg_21 hValueEqZero_19 α.1.1.1) α.2).2.1 j k) hValueNonneg_21 hOneBound_22 m
  have hSumNonneg : 0 ≤ ∑ α : ((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1),
      MatrixInProof.wt (matrixInProof_103 ⌊cp * m / 2⌋₊ (artinLSeries_20 f α.1.1.1) α.2) η m 0 (logInProof_3 η) :=
    Finset.sum_nonneg fun α _ => valueNonneg_26 _ hValueNonneg_21.le _ _ _
  have hValuePos_32 : 0 ≤ artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) := by unfold artinLSeries_9; exact mul_nonneg hC0Impl (by positivity)
  have heq : (0 : ℝ) ≤ eq' * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hl2Impl
  have shortInProof_3 : (0 : ℝ) ≤ (max (max C₁ C₂) (max C₃ C₄)) * sc.n := mul_nonneg hC0Impl (Nat.cast_nonneg _)
  obtain ⟨S₃⟩ := hS (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_right _ _)) hOrder_17 B x w sc h η m ⌊cp * m / 2⌋₊ ((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ)
    (fun α => artinLSeries_20 f α.1.1) N' eq' e₁ e₁' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε))
    hMaxEqArtinLSeries hx1 (powLeLeTrans hN.sideInProof_3 rfl le_rfl hCardIdentity_114.le) hN.clog hN.hLogLePow_9 hr1 (by exact_mod_cast hmn)
    (by exact_mod_cast hrm.le.trans hmn) hCastSuccIdentity hHahnSeriesDistinct hN.hValueNonpos hN.hExpBound_6 hN.hPowBound_66 hN.N'_le
    hN.hPowLeEq_2 hN.hPowLeEq_4 hN.hPowBound_63 hN.hPowBound_56 hN.hPowBound_59 hN.hPowBound_55 hN.hEqLeAdd hN.hEqBound_2 hN.hEqBound
    (Real.one_le_rpow (by linarith [hN.sideInProof_2.ge]) hC0Impl) hN.R₂
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hSumNonneg) heq)
      (mul_nonneg (mul_nonneg (mul_nonneg hC0Impl (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hX₁ (by positivity))))
    (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hN.D₂
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMvPolynomialEval (by linarith : (0 : ℝ) ≤ h)) heq
      rw [hcard2] at h1 ⊢
      unfold artinLSeries_9
      linarith)
    hValuePos_32 (le_of_eq (by unfold artinLSeries_9; ring))
    (add_nonneg (mul_nonneg (mul_nonneg hC0Impl (by positivity)) hSqrtEqBy_7) (Real.rpow_nonneg hT0Impl _)) hN.hSqrtLePow_5
    (add_nonneg (add_nonneg (mul_nonneg hC0Impl (add_nonneg (mul_nonneg hC0Impl hε) hErrBound))
      (mul_nonneg (mul_nonneg hC0Impl (by positivity)) hSqrtEqBy_7)) (Real.rpow_nonneg hSideIdentity_5 _)) hN.totalDegreeBound_10 hN.hEqLePow
    (add_nonneg (add_nonneg (mul_nonneg hC0Impl (add_nonneg (mul_nonneg hC0Impl hδ) hErrBound))
      (mul_nonneg (mul_nonneg hC0Impl (by positivity)) hSqrtEqBy_7)) (Real.rpow_nonneg hSideIdentity_5 _))
    (by linarith [hN.hPowLeSide_2]) (by linarith [hN.monotoneLe])
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC0Impl (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg hC0Impl (by positivity)) hSqrtEqBy_7)) hErrBound)
    (div_nonneg hC0Impl hT0Impl) (by norm_num) (by linarith [hN.hPowBound_57]) S₂
  have hSideIdentity_3 : (1 : ℝ) ≤ hOrder_17 := by linarith [hN.sideInProof_3.ge]
  have hLeTransIdentity_28 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow hSideIdentity_3 (by positivity)) hN.hPowBound_66
  have hValueNonneg_61 : 0 < N' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at hLeTransIdentity_28; linarith
  have hMulEqBy_225 : Nonempty (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') := by
    obtain ⟨g⟩ := hHahnSeriesDistinct
    exact ⟨(g, ⟨0, hValueNonneg_61⟩)⟩
  have hCardIdentity_115 : Fintype.card ((((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, hCardIdentity_169, Fintype.card_fin, Fintype.card_fin]
  have hcard3 : (Fintype.card ((((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [hCardIdentity_115]; push_cast; ring
  have hFinitePlaceEqLog := artinLSeriesLeCard (fun α : (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1) =>
      matrixInProof_111 (matrixInProof_103 ⌊cp * m / 2⌋₊ (artinLSeries_20 f α.1.1.1.1) α.2) (1 / 2))
    (fun α j k => le_trans tsub_le_self
      ((logInProof_37 hr1 (hValueEqZero_19.1 α.1.1.1.1) (logNonneg_16 hValueNonneg_21 hValueEqZero_19 α.1.1.1.1) α.2).2.1 j k)) hValueNonneg_21 hOneBound_22 m
  have hSumNonneg_2 : 0 ≤ ∑ α : (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
      MatrixInProof.wt (matrixInProof_111 (matrixInProof_103 ⌊cp * m / 2⌋₊ (artinLSeries_20 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (logInProof_3 η) :=
    Finset.sum_nonneg fun α _ => valueNonneg_26 _ hValueNonneg_21.le _ _ _
  have hMaxNonneg : 0 ≤ artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    unfold artinLSeries_9 at hValuePos_32 ⊢; exact mul_nonneg hC0Impl (add_nonneg hValuePos_32 (by positivity))
  have hLogEqMulNonneg_10 : (0 : ℝ) ≤ eq₂ * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hl2Impl
  have hExpConditionEqBy : ExpCondition_2 η m (fun α : (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') => artinLSeries_20 f α.1.1.1) := by
    unfold ExpCondition_2 at hValueEqZero_19 ⊢
    exact ⟨fun α k => hValueEqZero_19.1 α.1.1.1 k, fun α k => hValueEqZero_19.2 α.1.1.1 k⟩
  have frameInProof_9 : h * (∑ α : (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
        MatrixInProof.wt (matrixInProof_111 (matrixInProof_103 ⌊cp * m / 2⌋₊ (artinLSeries_20 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (logInProof_3 η)) * (eq₂ * Real.log 2) +
      (max (max C₁ C₂) (max C₃ C₄)) * h * Fintype.card ((((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) * (artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) ≤
      h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * m * (eq₂ * Real.log 2) +
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFinitePlaceEqLog (by linarith : (0 : ℝ) ≤ h)) hLogEqMulNonneg_10
    rw [hcard3] at h1 ⊢
    have h2 : (max (max C₁ C₂) (max C₃ C₄)) * h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) *
        (artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) =
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
      conv_rhs => rw [artinLSeries_9]
      ring
    linarith
  obtain ⟨S₄, ζ, hζ, valuationAlgebraMap_5⟩ := hM (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_right _ _)) nEq_2 B x w sc h η β m ⌊cp * m / 2⌋₊
    (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') (fun α => artinLSeries_20 f α.1.1.1) N'' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (artinLSeries_9 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)))
    hMaxEqArtinLSeries hx1 (powLeLeTrans hN.sideInProof_5 rfl le_rfl hCardIdentity_115.le) hN.clog hβ hAddBound_15 hr1 hrm.le (by exact_mod_cast hmn)
    hExpConditionEqBy (fun α k hk => mulBoundInProof_206 hcp hValueNonneg_21 hOneBound_22 hβ hAddBound_15 sideInProof_9 α.1.1.1 k hk) hMulEqBy_225 hN.hValueNonpos hN.hExpBound_7
    hN.hPowBound_50 hN.hPowBound_69 hN.hLogBound_32
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hSideIdentity_3 hC0Impl) hLeTransIdentity_28) hN.R₃
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hSumNonneg_2) hLogEqMulNonneg_10)
      (mul_nonneg (mul_nonneg (mul_nonneg hC0Impl (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hValuePos_32 (by positivity))))
    (le_trans frameInProof_9 hN.D₃) hMaxNonneg (le_of_eq (by unfold artinLSeries_9; ring))
    hN.hPowLeN hN.hNLeT
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [frameInProof_9]) (by norm_num))
      (Nat.cast_nonneg _)) hN.nLog)
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC0Impl (by positivity)) hSqrtEqBy_7) (Real.rpow_nonneg hT0Impl _)) (mul_nonneg (by norm_num) (Real.rpow_nonneg hT0Impl _))))
    hN.hSqrtLePow_6 (mul_nonneg hC0Impl (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC0Impl (add_nonneg (mul_nonneg hC0Impl hε) hErrBound)) (mul_nonneg (mul_nonneg hC0Impl (by positivity)) hSqrtEqBy_7)) (Real.rpow_nonneg hSideIdentity_5 _)) hErrBound)) hN.hOneBound_18 (mul_nonneg hC0Impl (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC0Impl (add_nonneg (mul_nonneg hC0Impl hδ) hErrBound)) (mul_nonneg (mul_nonneg hC0Impl (by positivity)) hSqrtEqBy_7)) (Real.rpow_nonneg hSideIdentity_5 _)) hErrBound))
    (by linarith [hN.hPowLeSide]) (by linarith [hN.monotoneLe])
    (mul_nonneg hC0Impl (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC0Impl (by positivity)) (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg hC0Impl (by positivity)) hSqrtEqBy_7)) hErrBound) (div_nonneg hC0Impl hT0Impl)) hErrBound))
    (mul_nonneg (mul_nonneg hC0Impl (Nat.cast_nonneg _)) (div_nonneg hC0Impl hT0Impl))
    (mul_nonneg (mul_nonneg hC0Impl (Nat.cast_nonneg _)) (by positivity)) hN.hPowBound_47 S₃
  let iooCarrier : Fin (N₀ * κ * N' * N'') ≃ ((Fin N₀ × Fin κ) × Fin N') × Fin N'' :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _))
  let e' : DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'') ≃ (((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'' :=
    (Equiv.prodCongr (Equiv.refl _) iooCarrier).trans ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))) (Equiv.refl _)))
  let ePImpl : ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'') ≃ ((((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1) := Equiv.prodCongr e' (Equiv.refl _)
  have hcard4 : (Fintype.card (((((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := by rw [Fintype.card_congr ePImpl]
  have hSupportEqBy_5 : (∑ α : ((((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1),
      MatrixInProof.wt (matrixInProof_197 ⌊cp * m / 2⌋₊ (artinLSeries_20 f α.1.1.1.1.1) α.2) η ⌊cp * m / 2⌋₊ 0 ⌈Real.log 1.9 / η⌉) =
      matrixMatrix_8 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f := by
    unfold matrixMatrix_8
    exact (Fintype.sum_equiv ePImpl _ _ fun α => rfl).symm
  have hc0 : (0 : ℝ) ≤ Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (⌊cp * m / 2⌋₊ : ℝ) + 1 := by positivity
  letI : DecidableEq ((((DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') := instDecidableEqProd
  obtain ⟨I', hI'⟩ := ofApplyGtFam e' S₄
  obtain ⟨I'', hLhs⟩ := existsEm I'
    (D' := h * matrixMatrix_8 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
      subringMvPolynomial_2 * h * Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + sc.n ^ 2))
    (U' := U / 2)
    (R' := x * Real.sqrt (Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (ν' := Real.sqrt (subringMvPolynomial_2 * ⌊cp * m / 2⌋₊ * Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (by
      rw [hSupportEqBy_5, hcard4]
      have := mul_le_mul_of_nonneg_left hN.hSideLePow
        (mul_nonneg (by linarith : (0 : ℝ) ≤ h) hc0)
      linarith)
    (by
      rw [hcard4, Real.sqrt_mul hr0]
      have := mul_le_mul_of_nonneg_right hN.hSqrtLeX (Real.sqrt_nonneg (Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))
      linarith)
    hN.hSqrtLePow_2
    (by
      rw [hcard4, show (max (max C₁ C₂) (max C₃ C₄)) * Real.sqrt ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ)) =
        Real.sqrt ((max (max C₁ C₂) (max C₃ C₄)) ^ 2 * ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC0Impl]]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hN.hPowLeMul hc0
      linarith)
    (by linarith [hN.hSideBound_3]) hN.hZModLePow hN.hSqrtLePow_3 hN.hNLePow_2 hN.hNLePow
  refine ⟨I'', fun α => ζ (e' α.1, α.2), fun α => hζ _, ?_⟩
  rw [hLhs]
  have hLeTransIdentity := hI' ζ _ valuationAlgebraMap_5
  refine fun X hX => (hLeTransIdentity X hX).trans ?_
  rw [hcard4]
  exact mul_le_mul_of_nonneg_right hN.hArtinLSeriesLePow (Real.sqrt_nonneg _)

end ArtinLSeries.RampProfiles.NSideTheory
