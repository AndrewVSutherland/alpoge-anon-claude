module

public import P.ResidueBoxFamilies.RampProfiles.PushEqZero
public import P.ResidueBoxFamilies.RampProfiles.PowBound3
public import P.ResidueBoxFamilies.RampProfiles.CardBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem sideLePow (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → sc.n = n → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → AddMonoidAlgebraCondition η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ArtinLSeriesCondition_4 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (NeZeroMvPolynomialMatrixBoxData w sc h η (DerivationParCondition m r Λ × Fin N) (fun α => artinLSeries_20 f α.1) (2 ^ side)
      (h * (∑ α : DerivationParCondition m r Λ × Fin N, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α.1)) η m 0 (logInProof_3 η)) *
          (side * Real.log 2) +
        C * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + ResidueFamilyEstimates.oneInProof sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + ResidueFamilyEstimates.oneInProof sc 9)) := by
  obtain ⟨hSide_7, hA⟩ := SqrtRpowLeRpowOfExponentLeTheory.pushEqZero hH
  obtain ⟨hPowBound_160, hB⟩ := SqrtRpowLeRpowOfExponentLeTheory.powBoundInProof_813 hH
  refine ⟨max hSide_7 hPowBound_160, fun cp hcp => ?_⟩
  obtain ⟨CardBoxCondition, hCB, hB1⟩ := hB (3 / cp) (by positivity)
  refine ⟨CardBoxCondition + 2, by linarith, fun ce hce => ?_⟩
  obtain ⟨isAdicCompleteIdeal_2, hA1⟩ := hA ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cBImpl, hB2⟩ := hB1 ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max isAdicCompleteIdeal_2 cBImpl) 1, ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ hSet hn extInProof_4 hcnImpl hByIdentity_212 hrm hmn sizesInProof_7 hfm hN1 hN2
    he0 hCardBound_12 hY hη hE transcendentalZMod hρ hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl psumInProof
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [extInProof_4.ge]
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) extInProof_4.pow_le
  have hh : 0 ≤ h := le_trans (pow_nonneg (by linarith) _) hSet.hPowLeH
  have hLogEqDivLeSelf : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hOneStrictBound_2) hN1
  have hInlInrDistinct : (0 : ℝ) ≤ N := by linarith
  have inlInr : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
  have hM1 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty (DerivationParCondition m r Λ) :=
    ⟨⟨(Classical.arbitrary Λ, Fin.last m), by simp only [Fin.val_last]; omega⟩⟩
  have hMaxIdentity_7 : PowLeNamesEtaBoxData (max (max isAdicCompleteIdeal_2 cBImpl) 1) Θ sc h η (Fintype.card (DerivationParCondition m r Λ ⊕ SqrtRpowLeRpowOfExponentLeTheory.ArtinLSeriesCarrier m r Λ)) :=
    { extInProof_4 with names := le_trans (by exact_mod_cast SqrtRpowLeRpowOfExponentLeTheory.cardBound_185 m r Λ) extInProof_4.names }
  have hElimEqBy_12 : AddMonoidAlgebraCondition η (SqrtRpowLeRpowOfExponentLeTheory.elimInProof_38 (m := m) (r := r) f) := by
    intro α k hk
    rcases α with a | i
    · refine sizesInProof_7 a.1.1 k (fun h0 => hk ?_)
      show f a.1.1 k + (a.1.2 : ℕ) - m = 0
      have := a.1.2.is_le
      omega
    · refine sizesInProof_7 i.1.1 k (fun h0 => hk ?_)
      show f i.1.1 k + (i.1.2 : ℕ) - m = 0
      have := i.1.2.is_le
      omega
  have hDepPos_3 : ∀ α k, SqrtRpowLeRpowOfExponentLeTheory.elimInProof_38 (m := m) (r := r) f α k ≤ m := by
    intro α k
    rcases α with a | i
    · show f a.1.1 k + (a.1.2 : ℕ) - m ≤ m
      have := hfm a.1.1 k
      have := a.1.2.is_le
      omega
    · show f i.1.1 k + (i.1.2 : ℕ) - m ≤ m
      have := hfm i.1.1 k
      have := i.1.2.is_le
      omega
  obtain ⟨s, hs⟩ := hA1 (max (max isAdicCompleteIdeal_2 cBImpl) 1) (le_trans (le_max_left _ _) (le_max_left _ _)) Θ B x w sc h η n m r Λ f e₀ side N E ρ o ε U δ
    hSet hn extInProof_4 hcnImpl hrm hmn sizesInProof_7 hfm hN1 hN2 he0 hCardBound_12 hY hη hE transcendentalZMod hρ hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl psumInProof
  have hHDvdAlgebraMap : (N : ℝ) * (h / N) = h := by field_simp
  have hD0 : 0 ≤ matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E + h / N :=
    add_nonneg (SqrtRpowLeRpowOfExponentLeTheory.valueNonneg_240 f _ hh extInProof_4.subringMembershipIdentity hE) (div_nonneg hh hInlInrDistinct)
  have hMatrixMatrixEqBy_2 : (N : ℝ) * (matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) ≤ h * sc.T / 2 := by
    have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by omega)) extInProof_4.pow_le
    have : h * 4 ≤ h * sc.T := mul_le_mul_of_nonneg_left (by linarith [extInProof_4.ge]) hh
    rw [mul_add, hHDvdAlgebraMap]
    linarith
  obtain ⟨K⟩ := hB2 (max (max isAdicCompleteIdeal_2 cBImpl) 1) (le_trans (le_max_right _ _) (le_max_left _ _)) Θ B x w sc h η n m (DerivationParCondition m r Λ) (SqrtRpowLeRpowOfExponentLeTheory.ArtinLSeriesCarrier m r Λ)
    (SqrtRpowLeRpowOfExponentLeTheory.elimInProof_38 (m := m) (r := r) f) side N (matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) o ε U δ
    hSet hn hMaxIdentity_7 hcnImpl hmn hElimEqBy_12 hDepPos_3 (SqrtRpowLeRpowOfExponentLeTheory.cardBound_158 hcp Λ hByIdentity_212 hrm) hN1 hN2 hCardBound_12 hY hη hD0 hMatrixMatrixEqBy_2
    hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl s hs
  have hSumBoundLePow : (∑ α : DerivationParCondition m r Λ × Fin N, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α.1)) η m 0 (logInProof_3 η)) =
      N * ∑ α : DerivationParCondition m r Λ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α)) η m 0 (logInProof_3 η) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hsplit := SqrtRpowLeRpowOfExponentLeTheory.sideEqMatrix (h := h) (η := η) (r := r) f e₀ side E hfm hrm
  have hCardEqCardLeOfInjective : (Fintype.card (DerivationParCondition m r Λ ⊕ SqrtRpowLeRpowOfExponentLeTheory.ArtinLSeriesCarrier m r Λ) : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
    exact_mod_cast SqrtRpowLeRpowOfExponentLeTheory.cardBound_185 m r Λ
  have hClosedBallMembership : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
    mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hCardBound_25 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hLogEqDivLeSelf) hX1
  have f1 : h ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := le_mul_of_one_le_right hh hCardBound_25
  have f2 : (CardBoxCondition * h) * (Fintype.card (DerivationParCondition m r Λ ⊕ SqrtRpowLeRpowOfExponentLeTheory.ArtinLSeriesCarrier m r Λ) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) ≤
      (CardBoxCondition * h) * (Fintype.card (Λ × Fin (m + 1)) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hInlInrDistinct (by linarith))
    exact mul_le_mul_of_nonneg_left hCardEqCardLeOfInjective (mul_nonneg (by linarith) hh)
  have f3Impl : 0 ≤ h * Fintype.card (Λ × Fin (m + 1)) * N * E :=
    mul_nonneg (mul_nonneg (mul_nonneg hh (by linarith)) hInlInrDistinct) hE
  have f4 : 0 ≤ CardBoxCondition * (h * Fintype.card (Λ × Fin (m + 1)) * N * E) := mul_nonneg (by linarith) f3Impl
  have f5 : 0 ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by linarith
  have hD : (N : ℝ) * (matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) -
        N * h * (∑ i : SqrtRpowLeRpowOfExponentLeTheory.ArtinLSeriesCarrier m r Λ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (SqrtRpowLeRpowOfExponentLeTheory.elimInProof_38 (m := m) (r := r) f (Sum.inr i))) η m 0 (logInProof_3 η)) *
          (side * Real.log 2) +
        CardBoxCondition * h * Fintype.card (DerivationParCondition m r Λ ⊕ SqrtRpowLeRpowOfExponentLeTheory.ArtinLSeriesCarrier m r Λ) * N *
          (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * (∑ α : DerivationParCondition m r Λ × Fin N, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α.1)) η m 0 (logInProof_3 η)) *
          (side * Real.log 2) +
        (CardBoxCondition + 2) * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
    rw [hSumBoundLePow, hsplit]
    linarith [f1, f2, f3Impl, f4, f5, hHDvdAlgebraMap]
  have hR : Θ ^ CardBoxCondition * N ≤ Θ ^ (CardBoxCondition + 2) * N :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)) hInlInrDistinct
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hCBound_2 : (cBImpl : ℝ) ≤ ((max (max isAdicCompleteIdeal_2 cBImpl) 1 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_max_right isAdicCompleteIdeal_2 cBImpl) (le_max_left _ 1)
  have hU' : U - side * Real.log 2 - ((max (max isAdicCompleteIdeal_2 cBImpl) 1 : ℕ) : ℝ) * Real.log sc.T ≤
      U - side * Real.log 2 - cBImpl * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right hCBound_2 hLogBound_37
    linarith
  obtain ⟨st', hy⟩ := mvPolynomialInProof_2.mono hD hR le_rfl (by linarith : CardBoxCondition * ε + ResidueFamilyEstimates.oneInProof sc 9 ≤ (CardBoxCondition + 2) * ε + ResidueFamilyEstimates.oneInProof sc 9) K.st
  refine ⟨⟨st', ?_⟩⟩
  rw [hy]
  exact ArtinLSeries.BoxShearEstimates.artinLSeriesAct hU' (by linarith : CardBoxCondition * δ + ResidueFamilyEstimates.oneInProof sc 9 ≤ (CardBoxCondition + 2) * δ + ResidueFamilyEstimates.oneInProof sc 9) K.abv

end ArtinLSeries.RampProfiles
