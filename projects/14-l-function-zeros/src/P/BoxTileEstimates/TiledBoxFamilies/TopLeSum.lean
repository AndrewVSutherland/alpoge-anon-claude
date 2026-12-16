module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.LogBound2
public import P.BoxTileEstimates.TiledBoxFamilies.RangeIoiLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem topLeSum (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : MixedSampleSpace → Box N, IsUniformLocal Z → ∀ B : FamElimInrDepNilData, B.Is Z → radius (B.top w.A.toGaussianGeometry) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, rangeIoi_2 sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          conePairing ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
  obtain ⟨cbImpl, hb⟩ := logBound_67 hS (c₁ + 2)
  refine ⟨max cbImpl (c₁ + 6), ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z hZImpl B hBZ _hB
  have hchain := CardLeCardPiTheory.rangeIoiLeMatrix_7 e st N Q J u Z hZImpl B hBZ
    (fun B' hP => hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP)
    (fun B' hB' => CardLeCardPiTheory.addLePow_37 hC hZImpl hB')
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.valuePos
  have hcard := CardLeCardPiTheory.cardBound_111 hC
  set P : ℝ := sc.T ^ c₁ with hPdef
  have hP : 0 < P := by positivity
  have hpowImpl : P * sc.T ^ 6 ≤ sc.T ^ c := by
    rw [hPdef, ← pow_add]
    exact pow_le_pow_right₀ coefficientNormInProof (le_of_max_le_right hc)
  have hEqnEqBy : sc.e * (P * sc.T ^ 6) ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    calc sc.e * (P * sc.T ^ 6) ≤ sc.e * sc.T ^ c := mul_le_mul_of_nonneg_left hpowImpl he0.le
      _ ≤ (sc.T ^ c)⁻¹ * sc.T ^ c := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hA : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) ≤ 1 := by
    have hmarkedImpl : (Fintype.card σ : ℝ) * 100 ≤ sc.T * sc.T := mul_le_mul hcard hT (by norm_num) hT0Impl.le
    have hnn : 0 ≤ sc.e * sc.T ^ 2 * (P * sc.T ^ 2) := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2)
        = ((Fintype.card σ : ℝ) * 100) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := by ring
      _ ≤ (sc.T * sc.T) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := mul_le_mul_of_nonneg_right hmarkedImpl hnn
      _ = sc.e * (P * sc.T ^ 6) := by ring
      _ ≤ 1 := hEqnEqBy
  have hA' : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) ≤ (2 * P)⁻¹ := by
    rw [show (2 * P)⁻¹ = 1 / (2 * P) by ring, le_div_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hnn : 0 ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (2 * P)
        = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * 2 := by ring
      _ ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 hnn
      _ = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) := by ring
      _ ≤ 1 := hA
  have hB' : sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ (2 * P)⁻¹ := by
    have hEqInProof_38 : sc.T ^ (c₁ + 2) = P * sc.T ^ 2 := by rw [hPdef, pow_add]
    rw [hEqInProof_38, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 : (2 * P)⁻¹ * (P * sc.T ^ 2) = sc.T ^ 2 / 2 := by field_simp <;> ring
    rw [h3]
    nlinarith
  have hsum : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) + sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ P⁻¹ := by
    have h4 : (2 * P)⁻¹ + (2 * P)⁻¹ = P⁻¹ := by field_simp <;> ring
    linarith
  linarith

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory
