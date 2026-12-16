module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesEqLog
public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.RampProfiles.MatrixLog
public import P.ResidueBoxFamilies.RampProfiles.SqrtLePow
public import P.ResidueBoxFamilies.RampProfiles.LogBound
public import P.ResidueBoxFamilies.RampProfiles.SqrtBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.ToExtBigOperatorsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

theorem powBoundInProof_339 : ∀ c₀ : ℕ, ∃ naturalInProof_34 : ℕ, ∀ CutOutInWeightContainsSpecial : ℝ, 0 < CutOutInWeightContainsSpecial → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce →
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → sc.n = n → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → AddMonoidAlgebraCondition η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ CutOutInWeightContainsSpecial * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    (0 ≤ o + sc.T ^ (-(19 / 20 : ℝ)) ∧ o + sc.T ^ (-(19 / 20 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + ResidueFamilyEstimates.oneInProof sc 5 ∧ 2 * ε + ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 ∧ 0 ≤ 2 * δ + ResidueFamilyEstimates.oneInProof sc 5 ∧ N * D ≤ h * sc.T) ∧
      (1 ≤ (Θ ^ 5 * Real.sqrt N) ∧ (Θ ^ 5 * Real.sqrt N) ≤ sc.T ∧ 0 ≤ (N * D + h) ∧ (N * D + h) ≤ h * sc.T ∧ 0 ≤ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ (2 * ε + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 6) ∧ (2 * ε + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 6) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      (N * D + h) - N * ∑ i : σ₀, rangeIoi_8 sc.n ((MatrixInProof.matrixInProof_42 (g (Sum.inr i))).of_applyInProof h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * ∑ i : σ₀, rangeIoi_8 sc.n ((MatrixInProof.matrixInProof_42 (g (Sum.inr i))).of_applyInProof h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) + sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N * D - N * h * (∑ i : σ₀, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g (Sum.inr i))) η m 0 (logInProof_3 η)) * (side * Real.log 2) +
          C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N ∧
      (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      ((2 * ε + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 6) + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) ≤
        (C * ε + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      (2 * δ + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 6) * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N)) ≤
        (C * δ + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T ∧
      0 ≤ (side * Real.log 2) ∧ 0 ≤ Real.log sc.T := by
  intro c₀
  refine ⟨0, fun CutOutInWeightContainsSpecial hKc => ⟨70 + 2 * Real.sqrt CutOutInWeightContainsSpecial, by linarith [Real.sqrt_nonneg CutOutInWeightContainsSpecial], fun ce _ =>
    ⟨max (2 * c₀ + 1) (max 20000 ⌈1000 * Real.sqrt CutOutInWeightContainsSpecial⌉₊), fun c hc => ?_⟩⟩⟩
  intro Θ B x sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hSE hsn extInProof_4 hAlgebraMapLeT hmn hIcoInclusion hgm lieInProof_141 hPowIdentity_271 cardInProof_125 submoduleFrame_36
    hCardBound_12 hPowEqDivMulCancel hD transcendentalZMod hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl
  subst hsn
  have hC2Nonneg : 20000 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc₀ : 2 * c₀ + 1 ≤ c := (le_max_left _ _).trans hc
  have hcKImpl : 1000 * Real.sqrt CutOutInWeightContainsSpecial ≤ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hΘ := extInProof_4.ge
  have hPowBound_3 := extInProof_4.pow_le
  have hValueNonneg_21 := extInProof_4.subringMembershipIdentity
  have hTBound_2 : (100 : ℝ) ^ c ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hΘ c).trans hPowBound_3
  have coefficientNormInProof : 1 ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans hTBound_2
  have hT0Impl : 0 < sc.T := by linarith
  have hh := hSE.hPowLeH
  have hh1Impl : 1 ≤ h := (one_le_pow₀ coefficientNormInProof).trans hh
  have hLogBound_68 : Real.log sc.T ≤ Θ := by
    refine le_trans (Real.log_le_log hT0Impl ?_) extInProof_4.hT
    nlinarith
  have hx : 1 < x := by
    by_contra hx
    push_neg at hx
    have h1 : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx)
    have := hSE.addBound_6
    have := extInProof_4.hNBound
    omega
  have hxTImpl : x ≤ sc.T ^ (1 / (c : ℝ)) := by
    have hc0 : c ≠ 0 := by omega
    calc x = (x ^ c) ^ (1 / (c : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast (by linarith) hc0]
      _ ≤ sc.T ^ (1 / (c : ℝ)) := Real.rpow_le_rpow (by positivity) hSE.tEqLeSelfPowLe (by positivity)
  have hLogBound_39 : (sc.n : ℝ) ≤ 2 * sc.T ^ (1 / (c : ℝ)) := by
    have h1 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hSE.addBound_6
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set z : ℝ := (side : ℝ) * Real.log 2 with hz
  have hSideEqBy_7 : 1 ≤ side := by
    by_contra hs
    have hz0Impl : z = 0 := by rw [hz, show side = 0 by omega]; simp
    rw [hz0Impl, Real.zero_rpow (by norm_num)] at hPowEqDivMulCancel
    linarith
  have hz1Impl : Real.log 2 ≤ z := by
    rw [hz]
    exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by exact_mod_cast hSideEqBy_7)
  have hz0Impl : 0 ≤ z := (Real.log_nonneg (by norm_num)).trans hz1Impl
  have hM1 : 1 ≤ (Fintype.card (σ₁ ⊕ σ₀) : ℝ) := by
    have : 0 < Fintype.card (σ₁ ⊕ σ₀) := Fintype.card_pos
    exact_mod_cast this
  have hM₁ : 1 ≤ (Fintype.card σ₁ : ℝ) := by
    have : 0 < Fintype.card σ₁ := Fintype.card_pos
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ (by linarith)).trans hPowIdentity_271
  set S : ℝ := ∑ i : σ₀, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g (Sum.inr i))) η m 0 (logInProof_3 η) with hSdef
  have hwt : ∀ i : σ₀, 0 ≤ MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g (Sum.inr i))) η m 0 (logInProof_3 η) ∧
      MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g (Sum.inr i))) η m 0 (logInProof_3 η) ≤ m := fun i =>
    ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.logLeM hValueNonneg_21 (extInProof_4.arithmeticPos.trans (by norm_num)) fun j k => by
      simp only [MatrixInProof.matrixInProof_42]; split_ifs <;> norm_num
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hwt i).1
  have hSM : S ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
    calc S ≤ ∑ _i : σ₀, (m : ℝ) := Finset.sum_le_sum fun i _ => (hwt i).2
      _ = Fintype.card σ₀ * m := by simp
      _ ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
          have h1 : Fintype.card σ₀ ≤ Fintype.card (σ₁ ⊕ σ₀) := by rw [Fintype.card_sum]; omega
          have h2 : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
          exact mul_le_mul (by exact_mod_cast h1) h2 (by positivity) (by positivity)
  have hIsSaturatedIdentity : ∑ i : σ₀, rangeIoi_8 sc.n ((MatrixInProof.matrixInProof_42 (g (Sum.inr i))).of_applyInProof h η) = h * S := by
    rw [hSdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.artinLSeriesEqLog (by linarith) hValueNonneg_21 hmn
      (matrixLog_3 hValueNonneg_21 (hgm _) (hIcoInclusion _))
  have hl1Impl : Real.log ((2 ^ side : ℕ) : ℝ) = z := by
    rw [hz, Nat.cast_pow, Real.log_pow]; norm_num
  have hl2Impl : Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) = 5 * sc.n * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have realInProof_36 : Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) = z + 2 * sc.n * Real.log 2 := by
    rw [hz, Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hCardIdentity_55 : (((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ)) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    push_cast; ring
  have hCardIdentity_119 : ((Fintype.card (σ₁ × Fin N) : ℕ) : ℝ) = (Fintype.card σ₁ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardIdentity_117 : ((Fintype.card ((σ₁ ⊕ σ₀) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hl1Impl, hl2Impl, realInProof_36, ← Finset.sum_mul, hIsSaturatedIdentity, hCardIdentity_55, hCardIdentity_119, hCardIdentity_117]
  simp only [ResidueFamilyEstimates.oneInProof]
  have InrGtCondition := RpowNonnegRpowMulTheory.sqrtLePow_7 (n := sc.n) (M := Fintype.card (σ₁ ⊕ σ₀)) hC2Nonneg hTBound_2 hΘ hPowBound_3 hh hN1 cardInProof_125
    extInProof_4.names hLogBound_68 submoduleFrame_36 hLogBound_39 hD transcendentalZMod hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof
  have PB := RpowNonnegRpowMulTheory.logBound_362 (c₀ := c₀) (M := Fintype.card (σ₁ ⊕ σ₀)) (C := 70 + 2 * Real.sqrt CutOutInWeightContainsSpecial)
    hC2Nonneg hc₀ hTBound_2 hΘ hPowBound_3 hh hN1 cardInProof_125 hM1 extInProof_4.names hz1Impl submoduleFrame_36 hLogBound_39 hAlgebraMapLeT hD transcendentalZMod hε0 hSubMemPow hS0 hSM
    (by linarith [Real.sqrt_nonneg CutOutInWeightContainsSpecial])
  have submoduleInProof_14 := RpowNonnegRpowMulTheory.sqrtBound_31 (M := Fintype.card (σ₁ ⊕ σ₀)) (M₁ := Fintype.card σ₁)
    (C := 70 + 2 * Real.sqrt CutOutInWeightContainsSpecial) hC2Nonneg hTBound_2 hΘ hPowBound_3 hN1 extInProof_4.names hM₁ hKc lieInProof_141 hLogBound_68 hε0 hδ
    (by linarith [Real.sqrt_nonneg CutOutInWeightContainsSpecial]) (by linarith [Real.sqrt_nonneg CutOutInWeightContainsSpecial]) hcKImpl
  exact ⟨InrGtCondition.1, InrGtCondition.2.1, InrGtCondition.2.2.1, InrGtCondition.2.2.2.1, PB.1, PB.2, submoduleInProof_14.1, InrGtCondition.2.2.2.2.1, submoduleInProof_14.2.1, submoduleInProof_14.2.2,
    InrGtCondition.2.2.2.2.2.1, hz0Impl, InrGtCondition.2.2.2.2.2.2⟩

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.ToExtBigOperatorsTheory
