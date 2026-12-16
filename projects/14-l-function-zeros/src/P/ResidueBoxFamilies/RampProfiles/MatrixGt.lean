module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.RampProfiles.SubringIdentityIdentity
public import P.ResidueBoxFamilies.BoxSideParameters.MulBound
public import P.ResidueBoxFamilies.RationalPointProperty.MinGt
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLeLog
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries
public import P.ResidueBoxFamilies.RampProfiles.OfApplyIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2.MinLeMinRightTsubLeTsubRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem matrixGt_15 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (rEqZero : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : MatrixInProof.SubringLamCondition (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, hzeroImpl, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [hzeroImpl j k hj, rEqZero], fun j k hNeInProof => hsupp j k ?_⟩
  intro h0
  apply hNeInProof
  simp only [h0, rEqZero]

theorem matrixEqOfApply_2 (P : MatrixInProof) (f : ℝ≥0 → ℝ≥0) (rEqZero : f 0 = 0) (h η : ℝ) :
    MatrixInProof.of_applyInProof (fun j k => f (P j k)) h η = fun j μ => f (P.of_applyInProof h η j μ) := by
  funext j μ
  unfold MatrixInProof.of_applyInProof
  split_ifs <;> simp [rEqZero]

theorem logLtB {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have hLeTransIdentity_27 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have differentiableOnEqExp : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hLeTransIdentity_27)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right hLeTransIdentity_27 ht
  linarith

theorem oneBound_132 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem aLePow_9 {sc : UltrafilterTendstoAtTopRepData} (coefficientNormInProof : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * ResidueFamilyEstimates.oneInProof sc 4 + 11 * ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
  have hT0Impl : 0 < sc.T := by linarith
  have depCondition_6 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have e4 : ResidueFamilyEstimates.oneInProof sc 4 = ResidueFamilyEstimates.oneInProof sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl]
    norm_num
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos hT0Impl _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have h9Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg hT0Impl.le _
  have h21 : 21 * ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    rw [e4]
    calc 21 * (ResidueFamilyEstimates.oneInProof sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = ResidueFamilyEstimates.oneInProof sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ ResidueFamilyEstimates.oneInProof sc 9 * 1 := mul_le_mul_of_nonneg_left hinv h9Impl
      _ = ResidueFamilyEstimates.oneInProof sc 9 := mul_one _
  linarith

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2.MinLeMinRightTsubLeTsubRightTheory

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem matrixGt_26 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2))
      (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α => (matrixInProof_197 r (g α.1) α.2).of_applyInProof h η) (famBox_8 q₁ Y.y) (3 * sc.n * Real.log sc.Y)
      (U - C * r - c * Real.log sc.T) (10 * δ + ResidueFamilyEstimates.oneInProof sc 9) := by
  obtain ⟨mvPolynomialBound, hC⟩ := PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.logLeArtinLSeries_2 hH
  refine ⟨max mvPolynomialBound 20, 0, fun ce hce => ?_⟩
  have hLeTransIdentity_113 : mvPolynomialBound ≤ ce := le_trans (le_max_left _ _) hce
  have hLeTransIdentity_26 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce hLeTransIdentity_113
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hL0Impl : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLeT : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) H.step.pow_le
  have hPowEqInvAnti : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) hPowLeT (by positivity)
  have hValueNonneg_28 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hLogBound_40 := MinLeMinRightTsubLeTsubRightTheory.logLtB hValueNonneg_28
  have hLogBound_37 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow hT0Impl]; ring
  have hPowEqLeTrans_24 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ hOneStrictBound_2 (by norm_num))
  have hSBound_6 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right hPowEqLeTrans_24 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    refine ⟨?_, by linarith [H.step.oneLeMulOfOneLeOfOneLe], ?_⟩
    · have h1 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
      have h2 : (100 : ℝ) ^ 2500 ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (10 : ℝ) ^ 5000 = 100 ^ 2500 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := h3
        _ ≤ 100 ^ c := h2
        _ ≤ Θ ^ c := h1
        _ ≤ sc.T := H.step.pow_le
    · rw [H.isDedekindDomainNeIsIntegral.fderivEqElim, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0Impl.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_26)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.monotoneLe]
  have hθ : (1 / 10 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hValuePos_26 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hTBound_2
    have e : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by push_cast; ring
    rw [e]; linarith
  have hsupp := NSideTheory.logNonneg_16 H.hValuePos_2 H.depth
  have forAllData_2 : ∀ α : σ₀ × Fin (r + 1), (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).SubringLamCondition m 0 (logInProof_3 η) :=
    fun α => PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.matrixInProof_324 (NSideTheory.logInProof_37 H.hOneLeR (H.depth.1 α.1) (hsupp α.1) α.2) _
  have hp : ∀ (α : σ₀ × Fin (r + 1)) j μ, (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ ≤ 1 := fun α j μ => by
    unfold MatrixInProof.of_applyInProof
    split_ifs
    exacts [(forAllData_2 α).2.1 _ _, zero_le_one]
  have hq4 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _)) H.hPowLeQ
  have hLogLeU : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.hCardBound, H.arithmeticAllDegreesFormLe]
  have hMulLeT : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ coefficientNormInProof)
  have c1 : (q₁ : ℝ) ≤ q := (hMulLeT _ (Nat.cast_nonneg _)).trans H.hPowLeQ
  have hη : 0 < η := H.hValuePos_2
  have existsCongr : η ≤ 1 / 50 := by linarith [H.hLe_3]
  have hSubBound_2 : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.natAbsLeSubgroup
  have existsMemEqSupValuation : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : σ₀ × Fin (r + 1)),
      (∀ j μ, gg j μ = f ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.AtTopMeasureCondition sc Q gg) := by
    intro f hf rEqZero hf1 gg α hg Q _ hQ logInProof_156
    have hgeImpl : gg = fun j μ => f ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst hgeImpl
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2) j k))
      H.isDedekindDomainNeIsIntegral hη existsCongr hSubBound_2 hmn (MinLeMinRightTsubLeTsubRightTheory.matrixGt_15 (forAllData_2 α) f hf rEqZero hf1)).1 Q ?_ (by linarith)
    · rwa [MinLeMinRightTsubLeTsubRightTheory.matrixEqOfApply_2 _ _ rEqZero] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ := H.hPowBound_35
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := hMulLeT _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α)
          (fun j μ => min ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ) (1 / 10))) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α)
          (fun j μ => (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ - 1 / 10)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η +
          fun j μ => min ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ) (1 / 10)))) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η +
          fun j μ => (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ - 1 / 10))) := by
    intro Q _ hQ logInProof_156 α
    have hValueEqZero_29 := hQ α
    have hLogIdentity_120 := (logInProof_156 α).2
    refine ⟨existsMemEqSupValuation (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => min z (1 / 10)) (fun _ _ hzzImpl => min_le_min_right _ hzzImpl) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => z - 1 / 10) (fun _ _ hzzImpl => tsub_le_tsub_right hzzImpl _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ hzzImpl => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => MinLeMinRightTsubLeTsubRightTheory.oneBound_132 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 10)))
        (fun _ _ hzzImpl => by dsimp only; gcongr) (by simp)
        (fun z hz => MinLeMinRightTsubLeTsubRightTheory.oneBound_132 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 10)))
        (fun _ _ hzzImpl => by dsimp only; gcongr) (by simp)
        (fun z hz => MinLeMinRightTsubLeTsubRightTheory.oneBound_132 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120⟩
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := by
    obtain ⟨PrImpl, primeInProof_32⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
    exact ((sc.existsComputableEffectiveCase PrImpl primeInProof_32).1).trans (sc.existsComputableEffectiveCase PrImpl primeInProof_32).2
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) H.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hT0Impl.le hh1Impl
  have hPowEqLeTrans_19 : (5 : ℝ) ≤ sc.Y := by
    have : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    linarith [H.isDedekindDomainNeIsIntegral.mulBoundInProof_2]
  have hcell : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : NeZeroFamZModCellData w sc q₁
      (fun j μ => (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ - 1 / 10), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (matrixInProof_111 (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)) (1 / 10))
      H.isDedekindDomainNeIsIntegral hη existsCongr hSubBound_2 hmn (PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.matrixInProof_324 (forAllData_2 α) _)).2 q₁ ?_ ?_
    · rwa [PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.ofApplyIdentity_3] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ hT0Impl.le hhT c) (pow_nonneg hT0Impl.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) hPowEqLeTrans_19 _)
        _ ≤ q₁ := H.hPowBound_35
    · have hPosOfNeZeroIdentity_17 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      have := Real.log_le_log hPosOfNeZeroIdentity_17 c1
      linarith [H.hCardBound]
  have key1Impl := ResidueFamilyEstimates.minGt_4 (p := fun α => (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η)
    (θ := (1 / 10 : ℝ≥0)) (q' := fun _ : σ₀ × Fin (r + 1) => q₁)
    hByIdentity hσ hU' hθ hValuePos_26 hp (fun _ => hq4) (fun _ => hLogLeU) Y.y hex hcell Y.abv
  have hU2Impl : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hex2 : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α)
        (fun j μ => min ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ) (1 / 10))) := by
    intro Q _ hQ logInProof_156 α
    exact (hex Q hQ (fun α' => ⟨(logInProof_156 α').1, by linarith [(logInProof_156 α').2]⟩) α).2.1
  have key2Impl := ResidueFamilyEstimates.famGt_4 hByIdentity hσ hU2Impl 10 _ hex2 key1Impl
  have hfunImpl : (fun α : σ₀ × Fin (r + 1) => (matrixInProof_197 r (g α.1) α.2).of_applyInProof h η) =
      fun α => (10 : ℝ≥0) • fun j μ => min ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ) (1 / 10) := by
    funext α
    rw [oneBoundLeDivIffEq r H.hOneLeR (g α.1) α.2 (Fin.is_le α.2), ofApplyEqMin_2]
    funext j μ
    simp [Pi.smul_apply, smul_eq_mul]
  have hy : famBox_8 q₁ Y.y = FamImpl.smul 10 (famZMod_2 (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) Y.y) := rfl
  rw [hfunImpl, hy]
  refine BoxShearEstimates.artinLSeriesAct ?_ ?_ key2Impl
  · have h10Impl : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right h10Impl hL0Impl
    linarith
  · have hb := MinLeMinRightTsubLeTsubRightTheory.aLePow_9 coefficientNormInProof (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    have subNeZero : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
    rw [subNeZero]
    linarith

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2
