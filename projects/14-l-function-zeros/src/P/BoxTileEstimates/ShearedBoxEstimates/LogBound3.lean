module

public import P.BoxTileEstimates.ShearedBoxEstimates.LogLeCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxDistCommTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem logBound_457 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, c₁ + 200 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        dist ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
            entropyFiltration w.A.toGaussianGeometry B')
          ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤
            (sc.T ^ (c₁ + 3))⁻¹ ∧
        radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ≤ sc.T ∧
        radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) ∧
        dist (BinaryForms.roundedTruncation R (σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z)))
          (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B') ≤
            1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      0 ≤ (Fintype.card σ : ℝ) * Θ ^ 2 ∧ 0 ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      radius (entropyFiltration w.A.toGaussianGeometry B') ≤ sc.T ∧
      (∀ {Γ : Type} (f : Box N → Γ), radius (entropyFiltration w.A.toGaussianGeometry fun o => f (Z o)) ≤ sc.T) ∧
      (∀ {Γ : Type} (f : Box Q → Γ), radius (entropyFiltration w.A.toGaussianGeometry fun o => f (B' o)) ≤ sc.T) ∧
      3 * sc.T ^ 2 * (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ ∧
      2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹))) ≤ sc.G ∧
      (200 : ℝ) ≤ c ∧ (100 : ℝ) ≤ sc.T ∧ 0 < (sc.T ^ (c₁ + 3))⁻¹ ∧ (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := by
  obtain ⟨caImpl, hca⟩ := boxGt_2 hS (c₁ + 3)
  obtain ⟨cbImpl, hcb⟩ := InvEqOneDivCardLeTheory.powLeCoeffCondition_2 hS (c₁ + 3)
  refine ⟨caImpl + cbImpl + c₁ + 200, by omega, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi Θ hMBound_6 hHconst_2 J σ' hσ1 realInProof_65
    R hR B' Z hBZ
  have hCoeffDistinct : caImpl ≤ c := by omega
  have hCoeffDistinct_2 : cbImpl ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeLo : (1 : ℝ) ≤ lo := hEquivMapDomain.trans realInProof_65
  set ε : ℝ := (sc.T ^ (c₁ + 3))⁻¹ with univErase_21
  have hε0 : 0 < ε := by positivity
  have hSubMemPow : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hB : IsUniformLocal B' := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap_2 (Γ := Box Q) (Φ := Box N))
  have hZImpl : IsUniformLocal Z := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap (Φ := Box Q) (Γ := Box N))
  obtain ⟨hsq, -, -, hLogLePow_12⟩ := RevMeasureTheoryTheory.rangeIoiLeCard hc1 hC hst hOneLeLo hhi
  have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T := by
    have h1 := hC.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have hLogBound_38 : ∀ α, Real.log (N α) ≤ sc.T / 100 := fun α => by
    have inlInr : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have hScEqHT_2 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h1 := hC.hLe_4 α
    exact (Real.log_le_log inlInr ((le_mul_of_one_le_right inlInr.le hScEqHT_2).trans h1)).trans (hC.hLogBound_3 α)
  have linkInProof_3 : ∀ {Γ : Type} (f : Box N → Γ), radius (entropyFiltration w.A.toGaussianGeometry fun o => f (Z o)) ≤ sc.T := fun f =>
    CardEqZeroIffUnivEqEmptyTheory.tBound_12 w hZImpl f hT0Impl.le (logLeCard_2 hT0Impl.le hLogLePow_14 hLogBound_38)
  have hAevalEqDerivation : ∀ {Γ : Type} (f : Box Q → Γ), radius (entropyFiltration w.A.toGaussianGeometry fun o => f (B' o)) ≤ sc.T := fun f =>
    CardEqZeroIffUnivEqEmptyTheory.tBound_12 w hB f hT0Impl.le (logLeCard_2 hT0Impl.le hLogLePow_14 hC.hLogBound_3)
  have hF : radius (entropyFiltration w.A.toGaussianGeometry B') ≤ sc.T := hAevalEqDerivation (fun x => x)
  have hM0Impl : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hSqrtEqSqrtNonneg_2 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hsq2 : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt hM0Impl
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hFrameIdentity_4 : 0 ≤ Θ := hm0.trans hMBound_6
  have hcaseImpl : Fintype.card σ = 0 ∨ (1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 2 ∧ (1 : ℝ) ≤ Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · exact Or.inl h0
    · right
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have h1 := hLogLePow_12 α
      have h2 := hHconst_2 α
      have h3 := hC.hLogBound_3 α
      have hl2Impl := Real.log_two_gt_d9
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      have h5 : (m : ℝ) * 0.6931471803 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl2Impl.le hm0
      refine ⟨by linarith, by linarith, by exact_mod_cast hpos⟩
  have hA : √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 := by
    rcases hcaseImpl with h0 | ⟨hOneStrictBound_2, -, hM1⟩
    · simp [h0]
    · have hs1' : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 hM1
      have hs1 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (le_mul_of_one_le_right hSqrtEqSqrtNonneg_2 hs1').trans (Real.mul_self_sqrt hM0Impl).le
      have hTBound_3 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right hFrameIdentity_4 hOneStrictBound_2).trans (pow_two Θ).symm.le
      exact ⟨mul_le_mul hs1 hTBound_3 hFrameIdentity_4 hM0Impl, mul_le_mul_of_nonneg_left hTBound_3 hSqrtEqSqrtNonneg_2⟩
  have hcell : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ≤ sc.T ∧
      radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) := by
    intro u hu
    rcases hcaseImpl with h0 | ⟨hOneStrictBound_2, hMulLeT, hM1⟩
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [CardEqZeroIffUnivEqEmptyTheory.valueEqZero_638 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u Z]
      simp [radius, h0]
      linarith
    · have h2 := (hca c hCoeffDistinct w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC J u hu).2.1 Z hZImpl
      have h3 := (abs_le.mp h2).2
      have monicInProof_38 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left hMBound_6 hM0Impl
      have hn2 : radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ^ 2 ≤
          (Fintype.card σ : ℝ) * m + 1 := by linarith
      refine ⟨(pow_le_pow_iff_left₀ (valueNonneg _) hT0Impl.le two_ne_zero).1 ?_,
        (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 ?_⟩
      · have hCardEqMulLeMul_6 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 2) := mul_le_mul hLogLePow_14 hMulLeT hm0 hT0Impl.le
        have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT hT0Impl.le).trans (pow_two sc.T).symm.le
        linarith
      · have e1 : (2 * (√(Fintype.card σ : ℝ) * Θ)) ^ 2 = 4 * ((Fintype.card σ : ℝ) * Θ ^ 2) := by
          rw [mul_pow, mul_pow, hsq2]; ring
        rw [e1]
        have hTBound_3 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right hFrameIdentity_4 hOneStrictBound_2).trans (pow_two Θ).symm.le
        have e2 : (Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 := mul_le_mul_of_nonneg_left hTBound_3 hM0Impl
        have e3Impl : (1 : ℝ) ≤ Fintype.card σ * Θ ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hOneStrictBound_2)
        linarith
  have hInfinitePlace : 3 * sc.T ^ 2 * ε ≤ (sc.T ^ c₁)⁻¹ := by
    have isPreconnectedInProof_12 : 0 < sc.T ^ c₁ := by positivity
    calc 3 * sc.T ^ 2 * ε = (3 / sc.T) * (sc.T ^ c₁)⁻¹ := by
          rw [univErase_21]; field_simp; ring
      _ ≤ 1 * (sc.T ^ c₁)⁻¹ := by
          gcongr
          rw [div_le_one hT0Impl]; linarith
      _ = (sc.T ^ c₁)⁻¹ := one_mul _
  have hGBound_2 : 2 * (20 * sc.T * (1 + Real.log (sc.T / ε))) ≤ sc.G := by
    have e1 : sc.T / ε = sc.T ^ (c₁ + 4) := by rw [univErase_21, div_inv_eq_mul]; ring
    have e2 : Real.log (sc.T / ε) ≤ (c₁ + 4) * sc.T := by
      rw [e1, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos hT0Impl
      have h0 : (0 : ℝ) ≤ c₁ + 4 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have e3Impl : ((c₁ : ℝ) + 5) ≤ sc.T ^ (c₁ + 5) := by
      have h1 : ((c₁ + 5 : ℕ) : ℝ) < 2 ^ (c₁ + 5) := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ (c₁ + 5) ≤ sc.T ^ (c₁ + 5) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      push_cast at h1
      linarith
    have e4 : sc.T ^ (c₁ + 9) = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have e5 : sc.T ^ (c₁ + 9) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have hβ : sc.T ^ c ≤ g.β := isLtInProof_6.2.2.2.1
    have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hβ
    have e6 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15) _
    have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT hT0Impl.le).trans (pow_two sc.T).symm.le
    have hOrderBound : (40 : ℝ) ≤ sc.T ^ 2 := by linarith
    have hT2Impl : 0 ≤ sc.T ^ 2 := by positivity
    have e7Impl : 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ (c₁ + 9) := by
      have h1 : 40 * ((c₁ : ℝ) + 5) ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) := mul_le_mul hOrderBound e3Impl (by positivity) hT2Impl
      rw [e4]
      calc 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) * sc.T ^ 2 :=
            mul_le_mul_of_nonneg_right h1 hT2Impl
        _ = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have e8 : 40 * sc.T * (1 + Real.log (sc.T / ε)) ≤ 40 * sc.T * (1 + (c₁ + 4) * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hTT : sc.T ≤ sc.T ^ 2 := by linarith
    have intermediateFieldIndepConditionMap : 40 * sc.T * (1 + (c₁ + 4) * sc.T) ≤ 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 := by linarith
    linarith
  refine ⟨fun u hu => ?_, hA.1, hA.2, mul_nonneg hM0Impl (sq_nonneg Θ), mul_nonneg hSqrtEqSqrtNonneg_2 (sq_nonneg Θ), hF, linkInProof_3, hAevalEqDerivation,
    hInfinitePlace, hGBound_2, by exact_mod_cast (show 200 ≤ c by omega), hT, hε0, hSubMemPow⟩
  have hd := (hca c hCoeffDistinct w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC J u hu).1 B' Z hBZ
  refine ⟨hd, (hcell u hu).1, (hcell u hu).2, ?_⟩
  have algebraMapInProof_146 : (0 : ℝ) < σ' := by linarith
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ algebraMapInProof_146]; linarith
  have hIn := hcb c hCoeffDistinct_2 w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC J u hu _ hρ
  have h1 := distLeAdd_52 _ hσ1 hIn (pairVariables B' Z) hBZ
  have h2 : dist (σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z))
      (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B') ≤ σ' * ε := by
    rw [PrimeNeZeroLamSideData.famBoxEqZMod, ← RadialMetricAction.boxIdentity, RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left hd σ'.2
  rw [dist_comm] at h1
  linarith [dist_triangle (BinaryForms.roundedTruncation R (σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z)))
    (σ' • (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z))
    (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ σ' • entropyFiltration w.A.toGaussianGeometry B')]

end ArtinLSeries.BoxTileEstimates.BoxDistCommTheory
