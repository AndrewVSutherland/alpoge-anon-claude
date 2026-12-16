module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.SumBound
public import P.RationalPointApproximation.FamilyOperations.MatrixBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem logBound_67 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) → (∀ u, D₁.g u = zMod_9 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) → (∀ u, D₁.R u = R) →
      (∀ u, D₁.z u = BinaryForms.roundedTruncation R (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) →
        conePairing (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨c₀, -, hsetImpl⟩ := BoxDistCommTheory.logBound_457 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ hMBound_6 hHconst_2 J k ν hν hk
    hkT realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 R hR1 hR2Impl hR3 B' Z hBZ e₀ he₀ s realInProof_43 hs D D₁ hCastSuccIdentity hCastSuccEqZMod hDz lastCasesInProof_7 lastCasesInProof_10
  obtain ⟨hU, hA1, hA2, hA3, frameInProof_4, hF, linkInProof_3, hAevalEqDerivation, hInfinitePlace, hGBound_2, hPowIdentity_34, hT, hε0, hSubMemPow⟩ :=
    hsetImpl c hc w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ hMBound_6 hHconst_2 J σ' hσ1 realInProof_65 R hR2Impl B' Z hBZ
  have hZImpl : IsUniformLocal Z := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap (Φ := Box Q) (Γ := Box N))
  have hB : IsUniformLocal B' := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap_2 (Γ := Box Q) (Φ := Box N))
  obtain ⟨hPowStrictBound_2, hSurjOn, hLastCases_6, -⟩ := hU s realInProof_43
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have algebraMapInProof_146 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : radius ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) ≤
      radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := PrimeNeZeroLamSideData.distBound_242 ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)))
      ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) (entropyFiltration w.A.toGaussianGeometry B')
    linarith
  have hQc : IsFixedByStabilizer B' (σ' • entropyFiltration w.A.toGaussianGeometry B') := (submoduleMatrixIsClosed B').1.smul σ' _ (submoduleMatrix_3 hB.1)
  have hlab : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      radius y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := SumUnivCastSuccCastSuccTheory.distBound_194 y (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B')
    have e2 := PrimeNeZeroLamSideData.addBound_19 (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) (σ' • entropyFiltration w.A.toGaussianGeometry B')
    rw [valuationIdentity_3, valuationIdentity_3] at e2
    have e3Impl := mul_le_mul_of_nonneg_left (hU u hu).2.1 algebraMapInProof_146
    have e4 := mul_le_mul_of_nonneg_left hF algebraMapInProof_146
    linarith
  have hMulLeCard : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left hInfinitePlace hMulLeCard
  have h1 : ∀ u, dist (D₁.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B') ≤
      1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ := fun u => by
    rw [lastCasesInProof_10 u]; exact (hU (ν u) (realInProof_57 u)).2.2.2
  have core := HFLeSupTheory.matrixBound_124 (δ₁ := fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) hν hs hBZ D D₁ hCastSuccIdentity hCastSuccEqZMod
    (fun u => σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) (fun _ => σ' • entropyFiltration w.A.toGaussianGeometry B')
    (fun u => (submoduleMatrixIsClosed Z).1.smul σ' _ ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).fix Z hZImpl)) (fun _ => hQc) hDz h1
    ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z)
    ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).fix Z hZImpl) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).mean Z hZImpl) hPowStrictBound_2
  have hsum : ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) = k + 3 * k * σ' * (sc.T ^ (c₁ + 3))⁻¹ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hAddBound_16 : radius (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) ≤
      ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) + 3 * k * σ' * sc.T := by
    have e1 := PrimeNeZeroLamSideData.sumBound_89 D₁ hp0
    have e2 : ∑ u, radius (D₁.z u) ≤ ∑ _u : Fin k, ((1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T) :=
      Finset.sum_le_sum fun u _ => hlab (ν u) (realInProof_57 u) _ (h1 u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2 ⊢
    have e3Impl : (k : ℝ) * (2 * σ' * sc.T) ≤ 3 * k * σ' * sc.T := by nlinarith [hT]
    linarith
  have completionEqZero := HFLeSupTheory.addLePow_74 (k := k) (K := k) (M := Fintype.card σ) (c := c) (e₀ := e₀) (D := 3)
    hk1Impl (Nat.cast_nonneg k) (by linarith) (valueNonneg _) hSurjOn hLastCases_6 hA1 hA2 hA3 frameInProof_4 hPowIdentity_34 hε0.le hSubMemPow hEquivMapDomain hT he₀
    (by norm_num) (by norm_num) (valueNonneg _) hnx (by rw [hsum]) hAddBound_16
  linarith

theorem logBound_333 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D D₁ : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = zMod_9 (ν u)) → D.g (Fin.last k) = zMod_9 v → D₁.g (Fin.last k) = zMod_9 v →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = BinaryForms.roundedTruncation R (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) →
      D₁.z (Fin.last k) = BinaryForms.roundedTruncation R (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z) ⊞₂
        lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B')) →
        conePairing (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨c₀, -, hsetImpl⟩ := BoxDistCommTheory.logBound_457 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ hMBound_6 hHconst_2 J k ν hν hk
    realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 R hR1 hR2Impl hR3 B' Z hBZ e₀ he₀ s realInProof_43 hs v hvImpl hVDistinct hsvImpl D D₁ hCastSuccIdentity hCastSuccEqZMod lastCasesInProof_2 lastCasesInProof_11 hDz lastCasesInProof_3
    lastCasesInProof_7 lastCasesInProof_10 lastCasesInProof_6
  obtain ⟨hU, hA1, hA2, hA3, frameInProof_4, hF, linkInProof_3, hAevalEqDerivation, hInfinitePlace, hGBound_2, hPowIdentity_34, hT, hε0, hSubMemPow⟩ :=
    hsetImpl c hc w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ hMBound_6 hHconst_2 J σ' hσ1 realInProof_65 R hR2Impl B' Z hBZ
  have hZImpl : IsUniformLocal Z := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap (Φ := Box Q) (Γ := Box N))
  have hB : IsUniformLocal B' := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap_2 (Γ := Box Q) (Φ := Box N))
  obtain ⟨hPowStrictBound_2, hSurjOn, hLastCases_6, -⟩ := hU s realInProof_43
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have algebraMapInProof_146 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : radius ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) ≤
      radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := PrimeNeZeroLamSideData.distBound_242 ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)))
      ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) (entropyFiltration w.A.toGaussianGeometry B')
    linarith
  have hQc : IsFixedByStabilizer B' (σ' • entropyFiltration w.A.toGaussianGeometry B') := (submoduleMatrixIsClosed B').1.smul σ' _ (submoduleMatrix_3 hB.1)
  have hlab : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      radius y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := SumUnivCastSuccCastSuccTheory.distBound_194 y (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B')
    have e2 := PrimeNeZeroLamSideData.addBound_19 (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) (σ' • entropyFiltration w.A.toGaussianGeometry B')
    rw [valuationIdentity_3, valuationIdentity_3] at e2
    have e3Impl := mul_le_mul_of_nonneg_left (hU u hu).2.1 algebraMapInProof_146
    have e4 := mul_le_mul_of_nonneg_left hF algebraMapInProof_146
    linarith
  have hMulLeCard : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left hInfinitePlace hMulLeCard
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have ht0Impl : 0 ≤ lo := by linarith
  have mulIdentity_19 : 4 * lo ≤ k * σ' := by linarith
  have hn1 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z)) ≤ sc.T := linkInProof_3 (fun (z : Box N) π => e.mvPolynomialDvdAeval v z (e.up π))
  have hn2 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B')) ≤ sc.T := hAevalEqDerivation (fun (z : Box Q) π => e.mvPolynomialDvdAeval v z (e.up π))
  have lastInProof_6 : ((lo.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ ht0Impl]
    have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound]
    have e1 := mul_le_mul_of_nonneg_left hGBound_2 ht0Impl
    have e2 : lo * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) hG0Impl
    linarith
  have hlast := BoxDistCommTheory.distLeAdd_46 (SumUnivCastSuccCastSuccTheory.locGt_4 hZImpl.1 (fun (z : Box N) π => e.mvPolynomialDvdAeval v z (e.up π))) (SumUnivCastSuccCastSuccTheory.locGt_4 hB.1 (fun (z : Box Q) π => e.mvPolynomialDvdAeval v z (e.up π)))
    (by linarith) hε0 hSubMemPow hn1 hn2 lo.toNNReal lastInProof_6
  obtain ⟨ν', hCoeffEqAlgebraMap_3, hCastSuccLast⟩ : ∃ ν' : Fin (k + 1) → ℤ, (∀ u : Fin k, ν' u.castSucc = ν u) ∧ ν' (Fin.last k) = v :=
    ⟨Fin.lastCases (motive := fun _ => ℤ) v ν, fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hν' : Function.Injective ν' := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => rw [hCastSuccLast, hCoeffEqAlgebraMap_3] at hab; exact absurd hab.symm (hVDistinct j)
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [hCastSuccLast, hCoeffEqAlgebraMap_3] at hab; exact absurd hab (hVDistinct i)
      | cast j => rw [hCoeffEqAlgebraMap_3, hCoeffEqAlgebraMap_3] at hab; rw [hν hab]
  have hs' : ∀ u, s ≠ ν' u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hCastSuccLast]; exact hsvImpl
    | cast j => rw [hCoeffEqAlgebraMap_3]; exact hs j
  have hAlgebraMapIdentity_93 : ∀ u, D.g u = zMod_9 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hCastSuccLast]; exact lastCasesInProof_2
    | cast j => rw [hCoeffEqAlgebraMap_3]; exact hCastSuccIdentity j
  have hZModIdentity_77 : ∀ u, D₁.g u = zMod_9 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hCastSuccLast]; exact lastCasesInProof_11
    | cast j => rw [hCoeffEqAlgebraMap_3]; exact hCastSuccEqZMod j
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ∧
      P (Fin.last k) = lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z))
      (fun u => σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨matrixInProof_56, hToNat, hQl⟩ : ∃ matrixInProof_56 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, matrixInProof_56 u.castSucc = σ' • entropyFiltration w.A.toGaussianGeometry B') ∧
      matrixInProof_56 (Fin.last k) = lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B'))
      (fun _ => σ' • entropyFiltration w.A.toGaussianGeometry B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨hCastSucc_9, traceInProof_6, hMapAlgebraMapIdentity⟩ : ∃ hCastSucc_9 : Fin (k + 1) → ℝ, (∀ u : Fin k, hCastSucc_9 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      hCastSucc_9 (Fin.last k) = 1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, IsFixedByStabilizer Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact SumUnivCastSuccCastSuccTheory.submoduleMatrixGt_8 hZImpl.1 (fun (z : Box N) π => e.mvPolynomialDvdAeval v z (e.up π)) _
    | cast j => rw [hPc j]; exact (submoduleMatrixIsClosed Z).1.smul σ' _ ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν j) N).fix Z hZImpl)
  have hQ : ∀ u, IsFixedByStabilizer B' (matrixInProof_56 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact SumUnivCastSuccCastSuccTheory.submoduleMatrixGt_8 hB.1 (fun (z : Box Q) π => e.mvPolynomialDvdAeval v z (e.up π)) _
    | cast j => rw [hToNat j]; exact hQc
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact lastCasesInProof_3
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ matrixInProof_56 u) ≤ hCastSucc_9 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, hMapAlgebraMapIdentity, lastCasesInProof_6]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ ht0Impl]
      linarith
    | cast j => rw [hPc j, hToNat j, traceInProof_6 j, lastCasesInProof_10 j]; exact (hU (ν j) (realInProof_57 j)).2.2.2
  have core := HFLeSupTheory.matrixBound_124 hν' hs' hBZ D D₁ hAlgebraMapIdentity_93 hZModIdentity_77 P matrixInProof_56 hP hQ h0 h1
    ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z)
    ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).fix Z hZImpl) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).mean Z hZImpl) hPowStrictBound_2
  have hCastSuccEqBy : ∀ j : Fin k, radius (D₁.z j.castSucc) ≤ hCastSucc_9 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, hToNat j, traceInProof_6 j] at e1
    rw [traceInProof_6 j]
    exact hlab (ν j) (realInProof_57 j) _ e1
  have hLastEqBy : radius (D₁.z (Fin.last k)) ≤ hCastSucc_9 (Fin.last k) + 2 * lo * sc.T := by
    have e1 := SumUnivCastSuccCastSuccTheory.distBound_194 (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ matrixInProof_56 (Fin.last k))
    have e2 := PrimeNeZeroLamSideData.addBound_19 (P (Fin.last k)) (matrixInProof_56 (Fin.last k))
    have e3Impl : radius (P (Fin.last k)) ≤ lo * sc.T := by
      rw [hPl, valuationIdentity_3, Real.coe_toNNReal _ ht0Impl]; exact mul_le_mul_of_nonneg_left hn1 ht0Impl
    have e4 : radius (matrixInProof_56 (Fin.last k)) ≤ lo * sc.T := by
      rw [hQl, valuationIdentity_3, Real.coe_toNNReal _ ht0Impl]; exact mul_le_mul_of_nonneg_left hn2 ht0Impl
    linarith [h1 (Fin.last k)]
  have sumsImpl := SumUnivCastSuccCastSuccTheory.sumBound_97 hCastSucc_9 (fun u => radius (D₁.z u)) algebraMapInProof_146 hε0.le hT0Impl ht0Impl mulIdentity_19 traceInProof_6 hMapAlgebraMapIdentity hCastSuccEqBy hLastEqBy
  have hAddBound_16 := (PrimeNeZeroLamSideData.sumBound_89 D₁ hp0).trans sumsImpl.2
  have completionEqZero := HFLeSupTheory.addLePow_74 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) hk1Impl (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (valueNonneg _) hSurjOn hLastCases_6 hA1 hA2
    hA3 frameInProof_4 hPowIdentity_34 hε0.le hSubMemPow hEquivMapDomain hT he₀ (by norm_num) (by norm_num) (valueNonneg _) hnx sumsImpl.1 hAddBound_16
  linarith

theorem logBound_381 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = zMod_9 (ν u)) → D.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty →
      D₁.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = BinaryForms.roundedTruncation R (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) →
      D₁.z (Fin.last k) = BinaryForms.roundedTruncation R (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂
        hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) →
        conePairing (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) := by
  obtain ⟨c₀, -, hsetImpl⟩ := BoxDistCommTheory.logBound_457 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ hMBound_6 hHconst_2 J k ν hν hk
    realInProof_57 σ' hσ1 realInProof_65 hMulBound_45 R hR1 hR2Impl hR3 B' Z hBZ e₀ he₀ s realInProof_43 hs D D₁ hCastSuccIdentity hCastSuccEqZMod lastCasesInProof_2 lastCasesInProof_11 hDz lastCasesInProof_3
    lastCasesInProof_7 lastCasesInProof_10 lastCasesInProof_6
  obtain ⟨hU, hA1, hA2, hA3, frameInProof_4, hF, linkInProof_3, hAevalEqDerivation, hInfinitePlace, hGBound_2, hPowIdentity_34, hT, hε0, hSubMemPow⟩ :=
    hsetImpl c hc w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ hMBound_6 hHconst_2 J σ' hσ1 realInProof_65 R hR2Impl B' Z hBZ
  have hZImpl : IsUniformLocal Z := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap (Φ := Box Q) (Γ := Box N))
  have hB : IsUniformLocal B' := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap_2 (Γ := Box Q) (Φ := Box N))
  obtain ⟨hPowStrictBound_2, hSurjOn, hLastCases_6, -⟩ := hU s realInProof_43
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have algebraMapInProof_146 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : radius ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) ≤
      radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := PrimeNeZeroLamSideData.distBound_242 ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)))
      ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) (entropyFiltration w.A.toGaussianGeometry B')
    linarith
  have hQc : IsFixedByStabilizer B' (σ' • entropyFiltration w.A.toGaussianGeometry B') := (submoduleMatrixIsClosed B').1.smul σ' _ (submoduleMatrix_3 hB.1)
  have hlab : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      radius y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := SumUnivCastSuccCastSuccTheory.distBound_194 y (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B')
    have e2 := PrimeNeZeroLamSideData.addBound_19 (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) (σ' • entropyFiltration w.A.toGaussianGeometry B')
    rw [valuationIdentity_3, valuationIdentity_3] at e2
    have e3Impl := mul_le_mul_of_nonneg_left (hU u hu).2.1 algebraMapInProof_146
    have e4 := mul_le_mul_of_nonneg_left hF algebraMapInProof_146
    linarith
  have hMulLeCard : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left hInfinitePlace hMulLeCard
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have ht0Impl : 0 ≤ hi := by linarith
  have mulIdentity_19 : 4 * hi ≤ k * σ' := by linarith
  have hn1 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ≤ sc.T := linkInProof_3 (fun (z : Box N) (x : Pl ⊕ rInProof_4) => z (elimInr_18 e x))
  have hn2 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) ≤ sc.T := hAevalEqDerivation (fun (z : Box Q) (x : Pl ⊕ rInProof_4) => z (elimInr_18 e x))
  have lastInProof_6 : ((hi.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ ht0Impl]
    have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound]
    have e1 := mul_le_mul_of_nonneg_left hGBound_2 ht0Impl
    have e2 : hi * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) hG0Impl
    linarith
  have hlast := BoxDistCommTheory.distLeAdd_46 (SumUnivCastSuccCastSuccTheory.locGt_4 hZImpl.1 (fun (z : Box N) (x : Pl ⊕ rInProof_4) => z (elimInr_18 e x))) (SumUnivCastSuccCastSuccTheory.locGt_4 hB.1 (fun (z : Box Q) (x : Pl ⊕ rInProof_4) => z (elimInr_18 e x)))
    (by linarith) hε0 hSubMemPow hn1 hn2 hi.toNNReal lastInProof_6
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ∧
      P (Fin.last k) = hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z))
      (fun u => σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨matrixInProof_56, hToNat, hQl⟩ : ∃ matrixInProof_56 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, matrixInProof_56 u.castSucc = σ' • entropyFiltration w.A.toGaussianGeometry B') ∧
      matrixInProof_56 (Fin.last k) = hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B'))
      (fun _ => σ' • entropyFiltration w.A.toGaussianGeometry B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨hCastSucc_9, traceInProof_6, hMapAlgebraMapIdentity⟩ : ∃ hCastSucc_9 : Fin (k + 1) → ℝ, (∀ u : Fin k, hCastSucc_9 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      hCastSucc_9 (Fin.last k) = 1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, IsFixedByStabilizer Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact SumUnivCastSuccCastSuccTheory.submoduleMatrixGt_8 hZImpl.1 (fun (z : Box N) (x : Pl ⊕ rInProof_4) => z (elimInr_18 e x)) _
    | cast j => rw [hPc j]; exact (submoduleMatrixIsClosed Z).1.smul σ' _ ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν j) N).fix Z hZImpl)
  have hQ : ∀ u, IsFixedByStabilizer B' (matrixInProof_56 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact SumUnivCastSuccCastSuccTheory.submoduleMatrixGt_8 hB.1 (fun (z : Box Q) (x : Pl ⊕ rInProof_4) => z (elimInr_18 e x)) _
    | cast j => rw [hToNat j]; exact hQc
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact lastCasesInProof_3
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ matrixInProof_56 u) ≤ hCastSucc_9 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, hMapAlgebraMapIdentity, lastCasesInProof_6]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ ht0Impl]
      linarith
    | cast j => rw [hPc j, hToNat j, traceInProof_6 j, lastCasesInProof_10 j]; exact (hU (ν j) (realInProof_57 j)).2.2.2
  have core := HvvDetFinTwoOfTheory.matrixBound_199 hν hs hBZ D D₁ hCastSuccIdentity hCastSuccEqZMod lastCasesInProof_2 lastCasesInProof_11 P matrixInProof_56 hP hQ h0 h1
    ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z)
    ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).fix Z hZImpl) ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).mean Z hZImpl) hPowStrictBound_2
  have hCastSuccEqBy : ∀ j : Fin k, radius (D₁.z j.castSucc) ≤ hCastSucc_9 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, hToNat j, traceInProof_6 j] at e1
    rw [traceInProof_6 j]
    exact hlab (ν j) (realInProof_57 j) _ e1
  have hLastEqBy : radius (D₁.z (Fin.last k)) ≤ hCastSucc_9 (Fin.last k) + 2 * hi * sc.T := by
    have e1 := SumUnivCastSuccCastSuccTheory.distBound_194 (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ matrixInProof_56 (Fin.last k))
    have e2 := PrimeNeZeroLamSideData.addBound_19 (P (Fin.last k)) (matrixInProof_56 (Fin.last k))
    have e3Impl : radius (P (Fin.last k)) ≤ hi * sc.T := by
      rw [hPl, valuationIdentity_3, Real.coe_toNNReal _ ht0Impl]; exact mul_le_mul_of_nonneg_left hn1 ht0Impl
    have e4 : radius (matrixInProof_56 (Fin.last k)) ≤ hi * sc.T := by
      rw [hQl, valuationIdentity_3, Real.coe_toNNReal _ ht0Impl]; exact mul_le_mul_of_nonneg_left hn2 ht0Impl
    linarith [h1 (Fin.last k)]
  have sumsImpl := SumUnivCastSuccCastSuccTheory.sumBound_97 hCastSucc_9 (fun u => radius (D₁.z u)) algebraMapInProof_146 hε0.le hT0Impl ht0Impl mulIdentity_19 traceInProof_6 hMapAlgebraMapIdentity hCastSuccEqBy hLastEqBy
  have hAddBound_16 := (PrimeNeZeroLamSideData.sumBound_89 D₁ hp0).trans sumsImpl.2
  have completionEqZero := HFLeSupTheory.addLePow_74 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) hk1Impl (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (valueNonneg _) hSurjOn hLastCases_6 hA1 hA2
    hA3 frameInProof_4 hPowIdentity_34 hε0.le hSubMemPow hEquivMapDomain hT he₀ (by norm_num) (by norm_num) (valueNonneg _) hnx sumsImpl.1 hAddBound_16
  linarith

end ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory
