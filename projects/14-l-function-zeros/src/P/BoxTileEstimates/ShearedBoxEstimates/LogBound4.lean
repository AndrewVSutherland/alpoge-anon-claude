module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.PowIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.CardEqZeroIffUnivEqEmptyTheory

theorem logBound_406 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * rangeIoi_4 sc.n st - rangeIoi_10 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨c₀, -, polynomialPadicAlgCl_2⟩ := powBoundInProof_684 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J k ν hν hk
    hkT realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 hΛ hbig Z hZu e₀ he₀ s realInProof_43 zMod_271 D hCastSuccIdentity hDz
  obtain ⟨hzeroImpl, hε, hb, -⟩ := polynomialPadicAlgCl_2 c hc w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ hHconst_2 J σ' realInProof_65 hbig Z hZu
  obtain ⟨hsq, torsionPoints, -, -⟩ := rangeIoiEq e sc.n hzeroImpl
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hHiNonneg : 0 ≤ hi := by linarith
  have hSubMemPow : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, radius (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    have h1 : ∑ u, radius (D.z u) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => addBound_216 (hDz u) (hε _ (realInProof_57 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_nonneg hHiNonneg (by linarith : (0 : ℝ) ≤ sc.T)]
  have key := addLeMatrix_7 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (powIdentity_283 (by linarith) c₁) hSubMemPow (hε s realInProof_43)
    (hb s realInProof_43) hHiNonneg hMulBound_45 hS
  rw [hsq, torsionPoints]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hHiNonneg (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem logBound_283 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = zMod_9 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z)) ≤ e₀ →
      k * σ' * rangeIoi_4 sc.n st - rangeIoi_10 e sc.n st + lo * rangeIoi_13 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨c₀, -, polynomialPadicAlgCl_2⟩ := powBoundInProof_684 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J k ν hν hk
    realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 hΛ hbig Z hZu e₀ he₀ s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl D hCastSuccIdentity hDz lastCasesInProof_2 lastCasesInProof_3
  obtain ⟨hzeroImpl, hε, hb, logHeightInProof_10⟩ := polynomialPadicAlgCl_2 c hc w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ hHconst_2 J σ' realInProof_65 hbig Z hZu
  obtain ⟨hsq, torsionPoints, hupImpl, valuationInProof_86⟩ := rangeIoiEq e sc.n hzeroImpl
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hLoNonneg_2 : 0 ≤ lo := by linarith
  have hHiNonneg : 0 ≤ hi := by linarith
  have hSubMemPow : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, radius (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, radius (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => addBound_216 (hDz u) (hε _ (realInProof_57 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := addBound_216 lastCasesInProof_3 (logHeightInProof_10 (fun z π => e.mvPolynomialDvdAeval v z (e.up π)))
    rw [Real.coe_toNNReal _ hLoNonneg_2] at h2
    have h3 : lo * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right hlh (by linarith)
    linarith
  have key := addLeMatrix_7 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (powIdentity_283 (by linarith) c₁) hSubMemPow (hε s realInProof_43)
    (hb s realInProof_43) hHiNonneg hMulBound_45 hS
  rw [hsq, torsionPoints, hupImpl]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hHiNonneg (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem logBound_331 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ≤ e₀ →
      k * σ' * rangeIoi_4 sc.n st + hi * rangeIoiInr_2 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨c₀, -, polynomialPadicAlgCl_2⟩ := powBoundInProof_684 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hHconst_2 J k ν hν hk
    realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 hΛ hbig Z hZu e₀ he₀ s realInProof_43 zMod_271 D hCastSuccIdentity hDz lastCasesInProof_2 lastCasesInProof_3
  obtain ⟨hzeroImpl, hε, hb, logHeightInProof_10⟩ := polynomialPadicAlgCl_2 c hc w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ hHconst_2 J σ' realInProof_65 hbig Z hZu
  obtain ⟨hsq, torsionPoints, hupImpl, valuationInProof_86⟩ := rangeIoiEq e sc.n hzeroImpl
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hLoNonneg_2 : 0 ≤ lo := by linarith
  have hHiNonneg : 0 ≤ hi := by linarith
  have hSubMemPow : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, radius (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, radius (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => addBound_216 (hDz u) (hε _ (realInProof_57 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := addBound_216 lastCasesInProof_3 (logHeightInProof_10 (fun z x => z (elimInr_18 e x)))
    rw [Real.coe_toNNReal _ hHiNonneg] at h2
    have h3 : hi * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right le_rfl (by linarith)
    linarith
  have key := addLeMatrix_7 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (powIdentity_283 (by linarith) c₁) hSubMemPow (hε s realInProof_43)
    (hb s realInProof_43) hHiNonneg hMulBound_45 hS
  rw [hsq, valuationInProof_86]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hHiNonneg (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

end ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory
