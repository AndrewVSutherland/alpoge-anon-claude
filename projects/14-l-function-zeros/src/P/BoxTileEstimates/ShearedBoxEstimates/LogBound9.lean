module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound11
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound7
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound6
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound4
public import P.BoxTileEstimates.ShearedBoxEstimates.LocEqMeasure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

theorem logBound_262 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * rangeIoi_4 sc.n st - rangeIoi_10 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := BoxNeZeroTheory.logBound_349 hS (c₁ + 1)
  obtain ⟨cBImpl, hB⟩ := BoxNeZeroTheory.logBound_67 hS (c₁ + 1)
  obtain ⟨matrixInProof_81, hZImpl⟩ := BoxNeZeroTheory.logBound_406 hS c₁
  refine ⟨max cH (max cBImpl matrixInProof_81), ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J k ν hν hk hkT realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 hΛ Z hZu e₀ he₀ s realInProof_43 zMod_271 D hCastSuccIdentity hDz
  have hCLeH : cH ≤ c := (le_max_left _ _).trans hc
  have hCBound_2 : cBImpl ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have submoduleMatrix_215 : matrixInProof_81 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases hbig : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact hZImpl c submoduleMatrix_215 w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J ν hν hk hkT realInProof_57 σ' hσ1 realInProof_65 hMulBound_45
      hΛ hbig Z hZu e₀ he₀ s realInProof_43 zMod_271 D hCastSuccIdentity hDz
  push_neg at hbig
  obtain ⟨B', hB'⟩ := RevMeasureTheoryTheory.locEqMeasure Q Z hZu
  have hT2Impl : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.oneLtHaveIMem]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans isLtInProof_6.2.2.2.1
  have hG1Impl : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with hSubmoduleConditionEqMaxSubmodule
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have ofComplexInProof_7 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hR2Impl : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have hLastCases : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have hMulEqMulNonneg_81 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have hexpImpl : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have hPowBound_95 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right hPowBound_95 (by positivity)
    have subgroupInProof_13 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    have hPowEqPowLePowRight_178 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have hG3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hG1Impl
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hT2Impl
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have hMulLeCard : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv hMulLeCard
  have hHiNonneg : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hHiNonneg (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have hd1Impl : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have hd2Impl : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hD3EqAdd : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : BinaryForms.Data w.A.M k :=
    { g := D.g, det := D.det, pairwise_point_ne := D.pairwise_point_ne, z := fun u => BinaryForms.roundedTruncation R (σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)),
      R := fun _ => R, int := fun _ => BinaryForms.rangeStepIdentity R _ }
  have h1 := hH c hCLeH w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J ν hν hk hkT realInProof_57 σ' hσ1
    realInProof_65 hMulBound_45 hΛ R hR1 ofComplexInProof_7 hR2Impl B' Z hB' s realInProof_43 zMod_271 D₁ hCastSuccIdentity (fun _ => rfl) (fun _ => rfl)
  have h2 := hB c hCBound_2 w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ hMBound_6 hHconst_2 J ν hν hk hkT realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 R
    hR1 ofComplexInProof_7 hR2Impl B' Z hB' e₀ he₀ s realInProof_43 zMod_271 D D₁ hCastSuccIdentity hCastSuccIdentity hDz (fun _ => rfl) (fun _ => rfl)
  linarith


theorem logBound_215 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = zMod_9 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z)) ≤ e₀ →
      k * σ' * rangeIoi_4 sc.n st - rangeIoi_10 e sc.n st + lo * rangeIoi_13 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := BoxNeZeroTheory.logBound_289 hS (c₁ + 1)
  obtain ⟨cBImpl, hB⟩ := BoxNeZeroTheory.logBound_333 hS (c₁ + 1)
  obtain ⟨matrixInProof_81, hZImpl⟩ := BoxNeZeroTheory.logBound_283 hS c₁
  refine ⟨max cH (max cBImpl matrixInProof_81), ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J k ν hν hk hkT realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 hΛ Z hZu e₀ he₀ s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl D hCastSuccIdentity hDz lastCasesInProof_2 lastCasesInProof_3
  have hCLeH : cH ≤ c := (le_max_left _ _).trans hc
  have hCBound_2 : cBImpl ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have submoduleMatrix_215 : matrixInProof_81 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases hbig : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact hZImpl c submoduleMatrix_215 w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J ν hν hk realInProof_57 σ' hσ1 realInProof_65 hMulBound_45
      hΛ hbig Z hZu e₀ he₀ s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl D hCastSuccIdentity hDz lastCasesInProof_2 lastCasesInProof_3
  push_neg at hbig
  obtain ⟨B', hB'⟩ := RevMeasureTheoryTheory.locEqMeasure Q Z hZu
  have hT2Impl : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.oneLtHaveIMem]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans isLtInProof_6.2.2.2.1
  have hG1Impl : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with hSubmoduleConditionEqMaxSubmodule
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have ofComplexInProof_7 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hR2Impl : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have hLastCases : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have hMulEqMulNonneg_81 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have hexpImpl : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have hPowBound_95 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right hPowBound_95 (by positivity)
    have subgroupInProof_13 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    have hPowEqPowLePowRight_178 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have hG3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hG1Impl
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hT2Impl
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have hMulLeCard : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv hMulLeCard
  have hHiNonneg : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hHiNonneg (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have hd1Impl : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have hd2Impl : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hD3EqAdd : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : BinaryForms.Data w.A.M (k + 1) :=
    { g := D.g, det := D.det, pairwise_point_ne := D.pairwise_point_ne,
      z := fun u => BinaryForms.roundedTruncation R (Fin.lastCases (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z) ⊞₂ lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B')) (fun u' => σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u') N).Y (pairVariables B' Z)) u),
      R := fun _ => R, int := fun _ => BinaryForms.rangeStepIdentity R _ }
  have hz1Impl : ∀ u : Fin k, D₁.z u.castSucc = BinaryForms.roundedTruncation R (σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = BinaryForms.roundedTruncation R (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z) ⊞₂ lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c hCLeH w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J ν hν hk hkT realInProof_57 σ' hσ1
    realInProof_65 hMulBound_45 hΛ R hR1 ofComplexInProof_7 hR2Impl B' Z hB' s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl D₁ hCastSuccIdentity (fun _ => rfl) hz1Impl lastCasesInProof_2 hz2
  have h2 := hB c hCBound_2 w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ hMBound_6 hHconst_2 J ν hν hk realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 R
    hR1 ofComplexInProof_7 hR2Impl B' Z hB' e₀ he₀ s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl D D₁ hCastSuccIdentity hCastSuccIdentity lastCasesInProof_2 lastCasesInProof_2 hDz lastCasesInProof_3 (fun _ => rfl) hz1Impl hz2
  linarith


theorem logBound_197 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ≤ e₀ →
      k * σ' * rangeIoi_4 sc.n st + hi * rangeIoiInr_2 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := BoxNeZeroTheory.logBound_463 hS (c₁ + 1)
  obtain ⟨cBImpl, hB⟩ := BoxNeZeroTheory.logBound_381 hS (c₁ + 1)
  obtain ⟨matrixInProof_81, hZImpl⟩ := BoxNeZeroTheory.logBound_331 hS c₁
  refine ⟨max cH (max cBImpl matrixInProof_81), ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J k ν hν hk hkT realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 hΛ Z hZu e₀ he₀ s realInProof_43 zMod_271 D hCastSuccIdentity hDz lastCasesInProof_2 lastCasesInProof_3
  have hCLeH : cH ≤ c := (le_max_left _ _).trans hc
  have hCBound_2 : cBImpl ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have submoduleMatrix_215 : matrixInProof_81 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases hbig : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact hZImpl c submoduleMatrix_215 w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J ν hν hk realInProof_57 σ' hσ1 realInProof_65 hMulBound_45
      hΛ hbig Z hZu e₀ he₀ s realInProof_43 zMod_271 D hCastSuccIdentity hDz lastCasesInProof_2 lastCasesInProof_3
  push_neg at hbig
  obtain ⟨B', hB'⟩ := RevMeasureTheoryTheory.locEqMeasure Q Z hZu
  have hT2Impl : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.oneLtHaveIMem]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans isLtInProof_6.2.2.2.1
  have hG1Impl : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with hSubmoduleConditionEqMaxSubmodule
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have ofComplexInProof_7 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hR2Impl : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have hLastCases : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have hMulEqMulNonneg_81 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have hexpImpl : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have hPowBound_95 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right hPowBound_95 (by positivity)
    have subgroupInProof_13 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    have hPowEqPowLePowRight_178 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have hG3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hG1Impl
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hT2Impl
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have hMulLeCard : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv hMulLeCard
  have hHiNonneg : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hHiNonneg (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have hd1Impl : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have hd2Impl : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hD3EqAdd : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : BinaryForms.Data w.A.M (k + 1) :=
    { g := D.g, det := D.det, pairwise_point_ne := D.pairwise_point_ne,
      z := fun u => BinaryForms.roundedTruncation R (Fin.lastCases (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) (fun u' => σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u') N).Y (pairVariables B' Z)) u),
      R := fun _ => R, int := fun _ => BinaryForms.rangeStepIdentity R _ }
  have hz1Impl : ∀ u : Fin k, D₁.z u.castSucc = BinaryForms.roundedTruncation R (σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = BinaryForms.roundedTruncation R (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c hCLeH w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J ν hν hk hkT realInProof_57 σ' hσ1
    realInProof_65 hMulBound_45 hΛ R hR1 ofComplexInProof_7 hR2Impl B' Z hB' s realInProof_43 zMod_271 D₁ hCastSuccIdentity (fun _ => rfl) hz1Impl lastCasesInProof_2 hz2
  have h2 := hB c hCBound_2 w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ hMBound_6 hHconst_2 J ν hν hk realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 R
    hR1 ofComplexInProof_7 hR2Impl B' Z hB' e₀ he₀ s realInProof_43 zMod_271 D D₁ hCastSuccIdentity hCastSuccIdentity lastCasesInProof_2 lastCasesInProof_2 hDz lastCasesInProof_3 (fun _ => rfl) hz1Impl hz2
  linarith


end ArtinLSeries.BoxTileEstimates
