module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableLogHeight

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module LtAddOneIffLogHeightSwapTheory

private lemma isIntegralLeFinrank (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') {s₀ : L} {H B IsOpenIsConnectedCondition : ℝ}
    (hB : 0 ≤ B) (hLc : 0 ≤ IsOpenIsConnectedCondition) (hH : B < H) {N : ℕ} (inlInr : 0 < N) (hN1 : Real.exp H ≤ N)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hint : ∀ a, IsIntegral ℤ (s₀ * t a))
    (isIntegralAlgebraMap_4 : ∀ j, IsIntegral ℤ (algebraMap L L' s₀ ^ 𝒞.wt j * y j))
    (hbal_2 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B)
    (hy : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp IsOpenIsConnectedCondition * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :
    (∀ v, IsIntegral ℤ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)) ∧
    (∀ (φ : L' →+* ℂ) v, ‖φ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)‖ ≤
      Real.exp (IsOpenIsConnectedCondition + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    (∀ v, 𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y v = 𝒞.aevalIdentityLaurentPolynomial s₀ t y v / (N : L') ^ 𝒞.expBound v) ∧
    (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-(B + 1)) ≤ ‖φ (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y (Sum.inl a))‖) ∧
      ∀ v, ‖φ (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y v)‖ ≤ Real.exp (IsOpenIsConnectedCondition + B * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    ∀ v, logHeight₁ (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y v) ≤
      finrank ℚ L' * (IsOpenIsConnectedCondition + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)) +
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (H + 1)) := by
  classical
  have independentInProof_2 : 0 ≤ H + B := by linarith
  have hInlInrDistinct : (0 : ℝ) < N := by exact_mod_cast inlInr
  have hw0 : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hupImpl : ∀ (φ : L' →+* ℂ) a, ‖φ (algebraMap L L' (s₀ * t a))‖ ≤ Real.exp (H + B) := by
    intro φ a
    obtain ⟨-, _, h⟩ := hbal_2 (φ.comp (algebraMap L L'))
    exact normLeExp_6 (h a)
  have hxt : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)‖ ≤ Real.exp (IsOpenIsConnectedCondition + (H + B) * 𝒞.expBound v) := by
    intro φ v
    rcases v with a | j
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inl, Cone.expBound, Nat.cast_one, mul_one]
      exact (hupImpl φ a).trans (Real.exp_le_exp.mpr (by linarith))
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inr, Cone.expBound, map_mul, map_pow, norm_mul,
        norm_pow]
      have hISupNonnegIdentity : 0 ≤ ⨆ a, ‖φ (algebraMap L L' (t a))‖ :=
        Real.iSup_nonneg fun _ => norm_nonneg _
      have hsup : ‖φ (algebraMap L L' s₀)‖ * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ≤
          Real.exp (H + B) := by
        rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (Real.exp_pos _).le
        have := hupImpl φ a
        rwa [map_mul, map_mul, norm_mul] at this
      calc ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j * ‖φ (y j)‖
          ≤ ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j *
              (Real.exp IsOpenIsConnectedCondition * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :=
            mul_le_mul_of_nonneg_left (hy φ j) (by positivity)
        _ = Real.exp IsOpenIsConnectedCondition *
              (‖φ (algebraMap L L' s₀)‖ * ⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := by
            ring
        _ ≤ Real.exp IsOpenIsConnectedCondition * Real.exp (H + B) ^ 𝒞.wt j := by
            gcongr
        _ = Real.exp (IsOpenIsConnectedCondition + (H + B) * 𝒞.wt j) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
  have hdivImpl : ∀ v, 𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y v =
      𝒞.aevalIdentityLaurentPolynomial s₀ t y v / (N : L') ^ 𝒞.expBound v := by
    rintro (a | j)
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inl, Cone.expBound, pow_one, map_mul, map_div₀,
        map_natCast]
      ring
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inr, Cone.expBound, map_div₀, map_natCast, div_pow]
      ring
  have hExpEqBy_7 : ∀ v, Real.exp (H * 𝒞.expBound v) ≤ (N : ℝ) ^ 𝒞.expBound v := by
    intro v
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hN1 _
  have hLogHeight_5 : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)‖ ≤ Real.exp (IsOpenIsConnectedCondition + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) := by
    intro φ v
    refine (hxt φ v).trans (Real.exp_le_exp.mpr ?_)
    have := expBoundLeSum 𝒞 v
    nlinarith
  have hIsIntegralEqBy_16 : ∀ v, IsIntegral ℤ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v) := by
    rintro (a | j)
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inl]
      exact (hint a).map (algebraMap L L').toIntAlgHom
    · simpa [Cone.aevalIdentityLaurentPolynomial] using isIntegralAlgebraMap_4 j
  refine ⟨hIsIntegralEqBy_16, hLogHeight_5, hdivImpl, fun φ => ⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha, -⟩ := hbal_2 (φ.comp (algebraMap L L'))
    refine ⟨a, ?_⟩
    rw [hdivImpl]
    simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inl, Cone.expBound, pow_one, map_div₀, map_natCast,
      norm_div, Complex.norm_natCast]
    have h1 : Real.exp (H - B) ≤ ‖φ (algebraMap L L' (s₀ * t a))‖ :=
      expLeNorm_2 (by linarith) ha
    rw [le_div_iff₀ hInlInrDistinct]
    calc Real.exp (-(B + 1)) * N ≤ Real.exp (-(B + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h1
  · rw [hdivImpl, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc ‖φ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)‖ ≤ Real.exp (IsOpenIsConnectedCondition + (H + B) * 𝒞.expBound v) := hxt φ v
      _ = Real.exp (IsOpenIsConnectedCondition + B * 𝒞.expBound v) * Real.exp (H * 𝒞.expBound v) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (IsOpenIsConnectedCondition + B * (1 + ∑ j, (𝒞.wt j : ℝ))) * (N : ℝ) ^ 𝒞.expBound v := by
          gcongr
          · exact expBoundLeSum 𝒞 v
          · exact hExpEqBy_7 v
  · rw [hdivImpl, div_eq_mul_inv]
    have hLogBound_38 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp hInlInrDistinct]
      exact hN2
    have hLogEqLogNonneg_10 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast inlInr)
    have hW := expBoundLeSum 𝒞 v
    have h1 := logHeightLeFinrank_11 (hIsIntegralEqBy_16 v)
      (by positivity : (0 : ℝ) ≤ IsOpenIsConnectedCondition + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) (hLogHeight_5 · v)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.expBound v)⁻¹) ≤
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (finrank ℚ L' * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := logHeightLeFinrank_10 (K := L') N inlInr.ne'
      have hd : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
      have h4 : logHeight₁ (N : L') ≤ finrank ℚ L' * (H + 1) :=
        h3.trans (mul_le_mul_of_nonneg_left hLogBound_38 hd)
      exact mul_le_mul hW h4 (zero_le_logHeight₁ _) (by linarith)
    calc logHeight₁ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v * ((N : L') ^ 𝒞.expBound v)⁻¹)
        ≤ logHeight₁ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v) + logHeight₁ (((N : L') ^ 𝒞.expBound v)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ _ := by nlinarith

private lemma valueLogBound {FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData : ℕ → ℕ} (hFPImpl : NumberFieldFinrankCondition_122 FP)
    (distCone : CardNumberFieldCondition_7 MvPolynomialSubringCondition_2) (logHeightInProof_10 : CardNumberFieldCondition_9 IdealMvPolynomialCondition)
    (hSubmoduleLeM : ConeNumberFieldCondition_2 submoduleFrame) (hcomapEq : ConeNumberFieldCondition RelAevalAllRelData)
    (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (hs : 𝒞.CardEqnCondition N) (hg : g ≤ N)
    (hd : d ≤ N) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') (hgood : 𝒞.FinrankIntermediateFieldCondition d (K : ℝ) a₀ α t y) :
    ∃ D : PadicValNatData 𝒞 L L', D.IntermediateFieldAdjoinCondition_7 g t y ∧
      D.ExpValuationIdentityCondition (valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K) t y ∧
      logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤
        valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K * (logHeightFinrank t + 1) ∧
      logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤
        valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K * (logHeightFinrank t + 1) ∧
      (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤
        valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K * (logHeightFinrank t + 1)) ∧
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤
        valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K * (logHeightFinrank t + 1) ∧
      ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤
        valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K * (logHeightFinrank t + 1) := by
  obtain ⟨_, _, _, _, _, _, hNBound_7, _, hNatDegreeEqLtSuccSelf, _⟩ := id hs
  have scaleInProof_5 := hFPImpl N d hd
  have hCB := distCone N d 𝒞.θ hd hNBound_7
  have hLogHeight_2 := distCone N d 𝒞.Φ hd hNatDegreeEqLtSuccSelf
  have hAddLeZ_2 := logHeightInProof_10 N d g 𝒞.Φ hd hg hNatDegreeEqLtSuccSelf
  have extInProof_5 := hSubmoduleLeM 𝒞 N hs
  have hCD := hcomapEq 𝒞 N d hs hd
  generalize logHeightInProof_24 : ((FP N : ℕ) : ℝ) = CP at scaleInProof_5
  generalize logHeightInProof_27 : ((MvPolynomialSubringCondition_2 N : ℕ) : ℝ) = CardBoxCondition at hCB
  generalize logHeightInProof_26 : ((MvPolynomialSubringCondition_2 N : ℕ) : ℝ) = logHeightInProof_22 at hLogHeight_2
  generalize logHeightInProof_28 : ((IdealMvPolynomialCondition N : ℕ) : ℝ) = DifferentiableCondition_2 at hAddLeZ_2
  generalize submoduleFrame_39 : ((submoduleFrame N : ℕ) : ℝ) = IsDomainHenselianLocalRingCondition at extInProof_5
  generalize logHeightInProof_30 : ((RelAevalAllRelData N : ℕ) : ℝ) = InlPolynomialCondition at hCD
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = |CP| := ⟨_, rfl⟩
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = |CardBoxCondition| := ⟨_, rfl⟩
  obtain ⟨B', hLogHeight_13⟩ : ∃ B' : ℝ, B' = |logHeightInProof_22| := ⟨_, rfl⟩
  obtain ⟨Z, spaceInProof_38⟩ : ∃ Z : ℝ, Z = |DifferentiableCondition_2| := ⟨_, rfl⟩
  obtain ⟨IsOpenIsConnectedCondition, hLogHeight_33⟩ : ∃ IsOpenIsConnectedCondition : ℝ, IsOpenIsConnectedCondition = |IsDomainHenselianLocalRingCondition| := ⟨_, rfl⟩
  obtain ⟨uniformPointsIffValuationSubring, hLogHeight_17⟩ : ∃ uniformPointsIffValuationSubring : ℝ, uniformPointsIffValuationSubring = 1 + ∑ j, (𝒞.wt j : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, hLogHeight_12⟩ : ∃ k : ℝ, k = (𝒞.k₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨toSubringMembership, hSupportCoeff⟩ : ∃ toSubringMembership : ℝ, toSubringMembership = ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨finiteIndexInProof_5, hFiniteIndexTotalDegree⟩ : ∃ finiteIndexInProof_5 : ℕ, finiteIndexInProof_5 = ∑ f, (𝒞.W f).totalDegree := ⟨_, rfl⟩
  obtain ⟨EncArrTopEncData, hLogHeight_26⟩ : ∃ EncArrTopEncData : ℝ, EncArrTopEncData = IsOpenIsConnectedCondition + B * uniformPointsIffValuationSubring := ⟨_, rfl⟩
  obtain ⟨CastCharZeroIntegerData, hLogFiniteIndex⟩ : ∃ CastCharZeroIntegerData : ℝ, CastCharZeroIntegerData = Real.log (toSubringMembership + 1) + EncArrTopEncData * finiteIndexInProof_5 := ⟨_, rfl⟩
  obtain ⟨Δ, hPeriodPairIdentity_2⟩ : ∃ Δ : ℝ, Δ = d * (|(K : ℝ)| + |InlPolynomialCondition|) := ⟨_, rfl⟩
  obtain ⟨C₁, hLogHeight_18⟩ : ∃ C₁ : ℝ, C₁ = (P + B + 1) * (Δ + d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, hLogHeight_19⟩ : ∃ C₂ : ℝ, C₂ = B' * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) + B' + 1 :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hPdef ▸ abs_nonneg _
  have hB0 : 0 ≤ B := hBdefImpl ▸ abs_nonneg _
  have hMulNonneg_3 : 0 ≤ B' := hLogHeight_13 ▸ abs_nonneg _
  have hZ0 : 0 ≤ Z := spaceInProof_38 ▸ abs_nonneg _
  have hLogEqBy_20 : 0 ≤ IsOpenIsConnectedCondition := hLogHeight_33 ▸ abs_nonneg _
  have hW1Impl : 1 ≤ uniformPointsIffValuationSubring := by
    have : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [hLogHeight_17]; linarith
  have hk0Impl : 0 ≤ k := hLogHeight_12 ▸ Nat.cast_nonneg _
  have hSupportIdentity_5 : 0 ≤ toSubringMembership :=
    hSupportCoeff ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLogHeight_3 : 0 ≤ EncArrTopEncData := by rw [hLogHeight_26]; positivity
  have hByIdentity_10 : 0 ≤ CastCharZeroIntegerData := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ toSubringMembership + 1 by linarith)
    rw [hLogFiniteIndex]; positivity
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hValueNonneg_26 : 0 ≤ Δ := by rw [hPeriodPairIdentity_2]; positivity
  have hC₁ : P + B + 2 ≤ C₁ := by
    have : (P + B + 1) * 1 ≤ (P + B + 1) * (Δ + d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hLogHeight_18]; linarith
  have hC₂ : B' + 1 ≤ C₂ := by
    have : 0 ≤ B' * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) := by
      have : 0 ≤ C₁ * k := mul_nonneg (by linarith) hk0Impl
      positivity
    rw [hLogHeight_19]; linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (P + 1) + (EncArrTopEncData + B + 1) + (B' + 1) + Z * (B' + 2) +
    (2 * C₁ + P + 1) + (EncArrTopEncData + uniformPointsIffValuationSubring + 2 * uniformPointsIffValuationSubring * C₁) + (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CastCharZeroIntegerData) +
    Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := ⟨_, rfl⟩
  have hAlgebraMapEqBy : 0 ≤ Z * (B' + 2) := by positivity
  have insertOnePoint : 0 ≤ Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := by
    have : 0 ≤ C₂ := by linarith
    positivity
  have hWC : 0 ≤ 2 * uniformPointsIffValuationSubring * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have hDetNeZero : 0 ≤ 2 * k * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have hAddBound_40 : P + 1 ≤ C ∧ EncArrTopEncData + B + 1 ≤ C ∧ B' + 1 ≤ C ∧ Z * (B' + 2) ≤ C ∧
      2 * C₁ + P + 1 ≤ C ∧ EncArrTopEncData + uniformPointsIffValuationSubring + 2 * uniformPointsIffValuationSubring * C₁ ≤ C ∧
      2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CastCharZeroIntegerData ≤ C ∧
      Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) ≤ C := by
    have hTransLeIdentity : 0 ≤ C₁ := by linarith only [hC₁, hP0, hB0]
    have hValueNonneg_73 : 0 ≤ C₂ := by linarith only [hC₂, hMulNonneg_3]
    rw [hCdef]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hP0, hB0, hMulNonneg_3, hAlgebraMapEqBy, insertOnePoint, hTransLeIdentity, hValueNonneg_73, hWC, hDetNeZero, hLogHeight_3, hByIdentity_10, hW1Impl, hk0Impl]
  obtain ⟨hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hSubmoduleFrameIdentity, hLogHeight_28, inclInProof_2, hCA⟩ := hAddBound_40
  have hHPdefIdentity : CP ≤ P := hPdef ▸ le_abs_self CP
  have hHBdefIdentity : CardBoxCondition ≤ B := hBdefImpl ▸ le_abs_self CardBoxCondition
  have hLeAbsSelfIdentity_2 : logHeightInProof_22 ≤ B' := hLogHeight_13 ▸ le_abs_self logHeightInProof_22
  have hLeAbsSelfIdentity : IsDomainHenselianLocalRingCondition ≤ IsOpenIsConnectedCondition := hLogHeight_33 ▸ le_abs_self IsDomainHenselianLocalRingCondition
  have hSumIdentity_16 : IsOpenIsConnectedCondition + B * (1 + ∑ j, (𝒞.wt j : ℝ)) = EncArrTopEncData := by rw [hLogHeight_26, hLogHeight_17]
  have hCeq : C = valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K := by
    subst hCdef hLogHeight_19 hLogHeight_18 hLogFiniteIndex hLogHeight_26 hPeriodPairIdentity_2 hPdef hBdefImpl hLogHeight_13 spaceInProof_38 hLogHeight_33 hLogHeight_17 hLogHeight_12
      hSupportCoeff hFiniteIndexTotalDegree logHeightInProof_24 logHeightInProof_27 logHeightInProof_26 logHeightInProof_28 submoduleFrame_39 logHeightInProof_30
    simp only [valueLog, valueImpl, Nat.abs_cast]
  rw [← hCeq]
  obtain ⟨hdegImpl, hgen, hrel, -, ht0Impl, ⟨f₀, hf₀⟩, hdisc⟩ := hgood
  have hFinrankEqFinrankPos_6 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hFinrankEqBy_17 : (1 : ℝ) ≤ finrank ℚ L' := by
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L')
  have hFinrankIdentity_22 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hdegImpl
  have hJ0Impl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = logHeightFinrank t + 1 := ⟨_, rfl⟩
  rw [← hTdef]
  rw [← hTdef] at hdisc
  have coefficientNormInProof : 1 ≤ T := by linarith only [hJ0Impl, hTdef]
  have hFinrankIdentity : logHeight t + finrank ℚ L = finrank ℚ L * T := by
    rw [hTdef, logHeightFinrank]
    field_simp
  obtain ⟨hAlgebraMapEqBy_2, hDL, hPowEqModularForm⟩ := finrankLeLog_4 hdegImpl coefficientNormInProof hFinrankIdentity hdisc (hCD L L' hdegImpl t y hgen hrel)
  rw [← hPeriodPairIdentity_2] at hDL hPowEqModularForm
  have hFinrankIdentity_17 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hAlgebraMapEqBy_2
  have hLogHeightEqBy_10 : logHeight t ≤ d * T := by
    have := mul_le_mul_of_nonneg_right hFinrankIdentity_17 (by linarith only [coefficientNormInProof] : (0 : ℝ) ≤ T)
    linarith only [this, hFinrankIdentity, hFinrankEqFinrankPos_6]
  have hLogEqLogNonneg_25 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L
    exact_mod_cast Int.one_le_abs this)
  have hLogEqLogNonneg_29 : 0 ≤ Real.log |(discr L' : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L'
    exact_mod_cast Int.one_le_abs this)
  obtain ⟨H, hPInProof_3⟩ : ∃ H : ℝ, H = C₁ * T := ⟨_, rfl⟩
  have hByIdentity_115 : C₁ ≤ H := by
    have := mul_le_mul_of_nonneg_left coefficientNormInProof (show 0 ≤ C₁ by linarith only [hC₁, hP0, hB0])
    rw [hPInProof_3]; linarith only [this]
  have algebraMapInProof_158 : P + B + 2 ≤ H := hC₁.trans hByIdentity_115
  have hH0 : 0 ≤ H := by linarith only [algebraMapInProof_158, hP0, hB0]
  have hAddEqBy_39 : P * (Δ + 1) ≤ C₁ := by
    have : 0 ≤ P * d + (B + 1) * (Δ + d + 1) := by positivity
    rw [hLogHeight_18]; linarith only [this]
  have hAddEqBy_41 : B * (d + Δ + 1) ≤ C₁ := by
    have : 0 ≤ (P + 1) * (Δ + d + 1) := by positivity
    rw [hLogHeight_18]; linarith only [this]
  have hAddEqBy_28 : ∀ D : ℝ, 0 ≤ D → D ≤ Δ * T → CP * (D + 1) ≤ H := by
    intro D hD0 hD
    calc CP * (D + 1) ≤ P * (D + 1) := mul_le_mul_of_nonneg_right hHPdefIdentity (by linarith only [hD0])
      _ ≤ P * ((Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hD, coefficientNormInProof]) hP0
      _ = (P * (Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right hAddEqBy_39 (by linarith only [coefficientNormInProof])
      _ = H := hPInProof_3.symm
  have hLogHeightEqBy_8 : CardBoxCondition * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H := by
    have h0 : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
      have := logHeight_nonneg t; linarith only [this, hLogEqLogNonneg_25]
    calc CardBoxCondition * (logHeight t + Real.log |(discr L : ℝ)| + 1)
        ≤ B * (logHeight t + Real.log |(discr L : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right hHBdefIdentity h0
      _ ≤ B * ((d + Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hLogHeightEqBy_10, hDL, coefficientNormInProof]) hB0
      _ = (B * (d + Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right hAddEqBy_41 (by linarith only [coefficientNormInProof])
      _ = H := hPInProof_3.symm
  obtain ⟨N, inlInr, hN1, hN2⟩ := expPos_5 hH0
  have hNlt : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr inlInr.ne'
  obtain ⟨θ, hSubfieldEqTop, hOneLeExp, hIsNonarchimedeanBound, hPowEqPowMul_2⟩ := scaleInProof_5 L hAlgebraMapEqBy_2 H (hAddEqBy_28 _ hLogEqLogNonneg_25 hDL)
  obtain ⟨θ', hLogHeight_15, hMaxEqMaxLt_2, hLogHeight_20, hLogHeight_32⟩ := scaleInProof_5 L' hdegImpl H (hAddEqBy_28 _ hLogEqLogNonneg_29 hPowEqModularForm)
  have hLogHeight_4 : CP < H := by linarith only [hHPdefIdentity, algebraMapInProof_158, hB0]
  obtain ⟨hInlIdentityInlInr_3, inlIdentity_10, hInlIdentityInlInr_2, hInlIdentityInlInr⟩ := expLeLogHeight θ hSubfieldEqTop hLogHeight_4 hOneLeExp hIsNonarchimedeanBound hPowEqPowMul_2 inlInr hN1 hN2
  obtain ⟨hLogHeight_25, hLogHeight_27, hLogHeight_24, hLogHeight_21⟩ :=
    expLeLogHeight θ' hLogHeight_15 hLogHeight_4 hMaxEqMaxLt_2 hLogHeight_20 hLogHeight_32 inlInr hN1 hN2
  have htne : t ≠ 0 := fun h => ht0Impl (by rw [h]; rfl)
  obtain ⟨s₀, hs₀, hint, hbal_2⟩ := hCB L hAlgebraMapEqBy_2 t htne H hLogHeightEqBy_8
  obtain ⟨isIntegralAlgebraMap_4, hy⟩ := extInProof_5 L L' t y hrel
  have hbal' : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B := by
    intro φ
    obtain ⟨a, h1, h2⟩ := hbal_2 φ
    exact ⟨a, by linarith only [h1, hHBdefIdentity], fun a' => (h2 a').trans (by linarith only [hHBdefIdentity])⟩
  have hy' : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp IsOpenIsConnectedCondition * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := fun φ j =>
    (hy φ j).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLeAbsSelfIdentity)
      (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _))
  have hCoeffBound : B < H := by linarith only [algebraMapInProof_158, hP0]
  obtain ⟨hLogHeight_22, hLogHeight_30, -, hxb, hxh⟩ :=
    isIntegralLeFinrank 𝒞 t y hB0 hLogEqBy_20 hCoeffBound inlInr hN1 hN2 hint (isIntegralAlgebraMap_4 s₀ hint) hbal' hy'
  rw [hSumIdentity_16] at hxb
  rw [← hLogHeight_17] at hxh
  have hFractionalIdealDistinct : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr inlInr.ne'
  obtain ⟨u, hudef⟩ : ∃ u : 𝒞.Φ → L',
      u = fun f => aeval (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y) (𝒞.W f) := ⟨_, rfl⟩
  have hW : ∀ f, aeval (𝒞.aevalIdentityLaurentPolynomial s₀ t y) (𝒞.W f) =
      (N : L') ^ 𝒞.k₁ * aeval (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y) (𝒞.W f) := by
    intro f
    simp only [aevalEqAlgebraMap_4, map_div₀, map_natCast, div_pow]
    field_simp
  have hubImpl : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y) (𝒞.W f))‖ ≤
      Real.exp CastCharZeroIntegerData := fun φ f => by
    have := aevalLeExp 𝒞 φ _ hLogHeight_3 (hxb φ).2 f
    rwa [← hSupportCoeff, ← hFiniteIndexTotalDegree, ← hLogFiniteIndex] at this
  obtain ⟨hInlInr_2, hInlInr_3⟩ := logHeightLeFinrank_15 𝒞 _ _ inlInr hH0 hByIdentity_10 hN2 hLogHeight_22 hW hubImpl
  rw [← hLogHeight_12] at hInlInr_2 hInlInr_3
  have logHeightInProof_13 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * (2 * k * (H + 1) + CastCharZeroIntegerData) := by
    rw [hudef]; exact hInlInr_2
  have hsN : algebraMap L L' (s₀ / N) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hs₀ hNlt)
  have hUNeDivNeZero : u ≠ 0 := by
    intro h
    have h' := congrFun h f₀
    simp only [hudef, aevalEqAlgebraMap_4, Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ hsN) hf₀ h'
  have hAddIdentity_37 : 0 ≤ k * (H + 1) + CastCharZeroIntegerData := by positivity
  have hLogHeightEqBy_11 : logHeight u ≤ d * ((C₁ * k + k + CastCharZeroIntegerData) * T) := by
    have h2 : k * (H + 1) + CastCharZeroIntegerData ≤ (C₁ * k + k + CastCharZeroIntegerData) * T := by
      have a1 : k * 1 ≤ k * T := mul_le_mul_of_nonneg_left coefficientNormInProof hk0Impl
      have a2 : CastCharZeroIntegerData * 1 ≤ CastCharZeroIntegerData * T := mul_le_mul_of_nonneg_left coefficientNormInProof hByIdentity_10
      rw [hPInProof_3]; linarith only [a1, a2]
    rw [hudef]
    exact hInlInr_3.trans (mul_le_mul hFinrankIdentity_22 h2 hAddIdentity_37 hd0Impl)
  obtain ⟨H', hLogHeight_14⟩ : ∃ H' : ℝ, H' = C₂ * T := ⟨_, rfl⟩
  have hByIdentity_101 : C₂ ≤ H' := by
    have := mul_le_mul_of_nonneg_left coefficientNormInProof (show 0 ≤ C₂ by linarith only [hC₂, hMulNonneg_3])
    rw [hLogHeight_14]; linarith only [this]
  have hValuePos_6 : 0 ≤ H' := by linarith only [hByIdentity_101, hC₂, hMulNonneg_3]
  have hLogHeightEqBy_12 : logHeightInProof_22 * (logHeight u + Real.log |(discr L' : ℝ)| + 1) ≤ H' := by
    have h0 : 0 ≤ logHeight u + Real.log |(discr L' : ℝ)| + 1 := by
      have := logHeight_nonneg u; linarith only [this, hLogEqLogNonneg_29]
    have hinImpl : logHeight u + Real.log |(discr L' : ℝ)| + 1 ≤
        (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) * T := by linarith only [hLogHeightEqBy_11, hPowEqModularForm, coefficientNormInProof]
    calc logHeightInProof_22 * (logHeight u + Real.log |(discr L' : ℝ)| + 1)
        ≤ B' * (logHeight u + Real.log |(discr L' : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right hLeAbsSelfIdentity_2 h0
      _ ≤ B' * ((d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) * T) := mul_le_mul_of_nonneg_left hinImpl hMulNonneg_3
      _ = (B' * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1)) * T := by ring
      _ ≤ C₂ * T := by
          have : B' * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) ≤ C₂ := by rw [hLogHeight_19]; linarith only [hMulNonneg_3]
          exact mul_le_mul_of_nonneg_right this (by linarith only [coefficientNormInProof])
      _ = H' := hLogHeight_14.symm
  obtain ⟨s', hs', hint', hHsHint⟩ := hLogHeight_2 L' hdegImpl u hUNeDivNeZero H' hLogHeightEqBy_12
  have hSubLeLog : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B' := by
    intro φ
    obtain ⟨f, h1, h2⟩ := hHsHint φ
    exact ⟨f, by linarith only [h1, hLeAbsSelfIdentity_2], fun f' => (h2 f').trans (by linarith only [hLeAbsSelfIdentity_2])⟩
  have hLogHeight_6 : B' < H' := by linarith only [hByIdentity_101, hC₂]
  obtain ⟨N', hValueNonneg_61, hLeTransIdentity_28, hPowIdentity_54⟩ := expPos_5 hValuePos_6
  obtain ⟨G, A, hG, hsum, hω, hA, hCoeffEqBy, coeffInProof_56⟩ :=
    expDistinct_2 g u hs' hMulNonneg_3 hLogHeight_6 hValueNonneg_61 hLeTransIdentity_28 hPowIdentity_54 hint' hSubLeLog logHeightInProof_13 (hAddLeZ_2 L' hdegImpl)
  rw [← spaceInProof_38] at hA coeffInProof_56
  have hMulEqBy_52 : ∀ {X h n : ℝ}, X ≤ C * T → 0 < n → h ≤ n * X → h / n ≤ C * T := by
    intro X h n hX hn hh
    rw [div_le_iff₀ hn]
    calc h ≤ n * X := hh
      _ ≤ n * (C * T) := mul_le_mul_of_nonneg_left hX hn.le
      _ = C * T * n := by ring
  have hFinrankIdentity_19 : (0 : ℝ) < finrank ℚ L := by linarith only [hFinrankEqFinrankPos_6]
  have hFinrankIdentity_26 : (0 : ℝ) < finrank ℚ L' := by linarith only [hFinrankEqBy_17]
  have hAddEqBy_45 : 2 * H + CP + 1 ≤ C * T := by
    have a1 : (P + 1) * 1 ≤ (P + 1) * T := mul_le_mul_of_nonneg_left coefficientNormInProof (by linarith only [hP0])
    have a2 : (2 * C₁ + P + 1) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right hSubmoduleFrameIdentity (by linarith only [coefficientNormInProof])
    rw [hPInProof_3]; linarith only [a1, a2, hHPdefIdentity]
  subst hudef
  refine ⟨⟨(θ' : L') / N, (θ : L) / N, s₀ / N, G, A⟩,
    ⟨hLogHeight_25, hInlIdentityInlInr_3, div_ne_zero hs₀ hNlt, hG, hsum⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ => (hLogHeight_27 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0])) (hLogHeight_24 φ ψ h)
  · exact fun φ => (inlIdentity_10 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0])) (hInlIdentityInlInr_2 φ ψ h)
  · intro φ
    obtain ⟨⟨a, ha⟩, hvImpl⟩ := hxb φ
    refine ⟨⟨a, le_trans (Real.exp_le_exp.mpr (by
        linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0])) ha⟩,
      fun v => (hvImpl v).trans (Real.exp_le_exp.mpr (by
          linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))⟩
  · intro φ
    obtain ⟨⟨f, hf⟩, hvImpl⟩ := hω φ
    refine ⟨⟨f, le_trans (Real.exp_le_exp.mpr (by
        linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0])) hf⟩,
      fun f => (hvImpl f).trans (Real.exp_le_exp.mpr (by
          linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))⟩
  · exact fun φ f => (hA φ f).trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))
  · exact hMulEqBy_52 hAddEqBy_45 hFinrankIdentity_26 hLogHeight_21
  · exact hMulEqBy_52 hAddEqBy_45 hFinrankIdentity_19 hInlIdentityInlInr
  · intro v
    rw [logHeightIdentity_3]
    refine hMulEqBy_52 ?_ hFinrankIdentity_26 (hxh v)
    have a1 : (EncArrTopEncData + uniformPointsIffValuationSubring) * 1 ≤ (EncArrTopEncData + uniformPointsIffValuationSubring) * T :=
      mul_le_mul_of_nonneg_left coefficientNormInProof (by linarith only [hLogHeight_3, hW1Impl])
    have a2 : (EncArrTopEncData + uniformPointsIffValuationSubring + 2 * uniformPointsIffValuationSubring * C₁) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right hLogHeight_28 (by linarith only [coefficientNormInProof])
    rw [hPInProof_3]; linarith only [a1, a2, hLogHeight_26]
  · refine hMulEqBy_52 ?_ hFinrankIdentity_26 hCoeffEqBy
    have a1 : (B' + 1 + 2 * k + CastCharZeroIntegerData) * 1 ≤ (B' + 1 + 2 * k + CastCharZeroIntegerData) * T :=
      mul_le_mul_of_nonneg_left coefficientNormInProof (by linarith only [hMulNonneg_3, hk0Impl, hByIdentity_10])
    have a2 : (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CastCharZeroIntegerData) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right inclInProof_2 (by linarith only [coefficientNormInProof])
    rw [hPInProof_3, hLogHeight_14]; linarith only [a1, a2]
  · intro f
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝒞.Φ := Nat.cast_nonneg _
    have b1Impl : (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * (B' + 1) ≤
        (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * ((B' + 1) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [hMulNonneg_3]) coefficientNormInProof)
        (by positivity)
    have b2Impl : (finrank ℚ L' : ℝ) * (B' + 2) ≤ finrank ℚ L' * ((B' + 2) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [hMulNonneg_3]) coefficientNormInProof)
        (by positivity)
    have b3Impl : Δ * T ≤ finrank ℚ L' * (Δ * T) := by
      have : 0 ≤ Δ * T := mul_nonneg hValueNonneg_26 (by linarith only [coefficientNormInProof])
      exact le_mul_of_one_le_left this hFinrankEqBy_17
    have hinImpl : (Fintype.card 𝒞.Φ : ℝ) * (finrank ℚ L' * (2 * H' + B' + 1)) +
        Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2) ≤
        finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) := by
      rw [hLogHeight_14]; linarith only [b1Impl, b2Impl, b3Impl, hPowEqModularForm]
    refine hMulEqBy_52 (X := Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) ?_ hFinrankIdentity_26 ?_
    · exact mul_le_mul_of_nonneg_right hCA (by linarith only [coefficientNormInProof])
    · calc _ ≤ _ := coeffInProof_56 f
        _ ≤ Z * (finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T)) :=
          mul_le_mul_of_nonneg_left hinImpl hZ0
        _ = _ := by ring


theorem hcomapEqBound : ComputableConditionCondition_15 := by
  rintro ⟨FP, submoduleFrameHcomapEq, hFPImpl⟩ ⟨MvPolynomialSubringCondition_2, submoduleFrameHcomapEq_3, distCone⟩ ⟨IdealMvPolynomialCondition, submoduleFrameHcomapEq_2, logHeightInProof_10⟩ ⟨submoduleFrame, submoduleFrameHcomapEq_4, hSubmoduleLeM⟩ ⟨RelAevalAllRelData, submoduleFrameHcomapEq_5, hcomapEq⟩
  refine ⟨bound FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData, computableBound_3 submoduleFrameHcomapEq submoduleFrameHcomapEq_3 submoduleFrameHcomapEq_2 submoduleFrameHcomapEq_4 submoduleFrameHcomapEq_5, ?_⟩
  intro 𝒞 N g d K a₀ α hs hg hd hK L L' _ _ _ _ _ t y hgood
  obtain ⟨D, hvImpl, hb, h₁, h₂, h₃, h₄, h₅⟩ :=
    valueLogBound hFPImpl distCone logHeightInProof_10 hSubmoduleLeM hcomapEq 𝒞 N g d K a₀ α hs hg hd L L' t y hgood
  have hC : valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K ≤
      bound FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData N := valueLogLeBound hs hd hK
  have hT : 0 ≤ logHeightFinrank t + 1 := by
    have : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hm : ∀ {x : ℝ}, x ≤ valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K * (logHeightFinrank t + 1) →
      x ≤ (bound FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData N : ℝ) * (logHeightFinrank t + 1) :=
    fun h => h.trans (mul_le_mul_of_nonneg_right hC hT)
  exact ⟨D, hvImpl, expExpLeExp hC hb, hm h₁, hm h₂, fun v => hm (h₃ v), hm h₄,
    fun f => hm (h₅ f)⟩

end Arithmetic.AbelianHeights
