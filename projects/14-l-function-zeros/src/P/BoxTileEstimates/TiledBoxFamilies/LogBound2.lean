module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.BoxGt2
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsNeZeroSubmodule2
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem sqrtBound_57 {t P s : ℝ} (ht : 100 ≤ t) (hP : 1 ≤ P) (hs0 : 0 ≤ s) (hs : s ≤ t) :
    2 * ((P ^ 2 * t ^ 4)⁻¹ + Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s)) ≤ P⁻¹ := by
  have ht0Impl : 0 < t := by linarith
  have hP0 : 0 < P := by linarith
  set a : ℝ := (P * t)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have hEvalGtElim : 1 ≤ P * t := by nlinarith
  have ha1Impl : a ≤ 1 := by rw [ha]; exact inv_le_one_of_one_le₀ hEvalGtElim
  have hE : (P ^ 2 * t ^ 4)⁻¹ = a ^ 2 * (t ^ 2)⁻¹ := by rw [ha]; ring
  have ht2Impl : 0 < t ^ 2 := by positivity
  have hb1 : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hb : (t ^ 2)⁻¹ * (1 + s) ≤ 1 := by
    rw [inv_mul_le_iff₀ ht2Impl]
    nlinarith
  have hinImpl : 2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s ≤ (2 * a) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    rw [hE]
    nlinarith [h3, sq_nonneg a]
  have hsq : Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ 2 * a :=
    calc Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ Real.sqrt ((2 * a) ^ 2) :=
          Real.sqrt_le_sqrt hinImpl
      _ = 2 * a := Real.sqrt_sq (by positivity)
  have he : (P ^ 2 * t ^ 4)⁻¹ ≤ a := by
    rw [hE]
    calc a ^ 2 * (t ^ 2)⁻¹ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)
      _ = a * a := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left ha1Impl ha0.le
      _ = a := mul_one a
  have hti : 6 * t⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one ht0Impl]
    linarith
  have h6Impl : 6 * a ≤ P⁻¹ := by
    rw [ha, mul_inv]
    calc 6 * (P⁻¹ * t⁻¹) = P⁻¹ * (6 * t⁻¹) := by ring
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left hti (inv_nonneg.2 hP0.le)
      _ = P⁻¹ := mul_one _
  linarith

theorem logBound_67 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
        dist ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
            entropyFiltration w.A.toGaussianGeometry B')
          ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, hIp⟩ := BoxIndicatorApplyLeTheory.boxGt_5 hS (2 * c₁ + 4)
  obtain ⟨c₃, hPointSubmoduleBound⟩ := BoxIndicatorApplyLeTheory.existsNeZeroSubmodule_6 hS (2 * c₁ + 4)
  refine ⟨max c₂ c₃, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z hBZ
  have hip := hIp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hBZ
  obtain ⟨Q₂, _, D, a₂, hU, ha₂, hSubmoduleMatrixGtAdd, hd⟩ :=
    hPointSubmoduleBound c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hBZ
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hB' : IsUniformLocal B' := (indepIff.1 hBZ).1
  have hV : IsUniformLocal fun o => zMod_2 (B' o) (Z o) :=
    FamilyOperations.comapGt (boxGtZMod (Q := Q) (N := N)) _ hBZ
  set a := (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) with famBoxZMod
  have ha : a.firstMoment = 0 := (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).mean _ hV
  have hfaImpl : IsFixedByStabilizer (pairVariables B' Z) a := by
    refine ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).fix _ hV).mono ?_
    intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    show zMod_2 (B' ω) (Z ω) = zMod_2 (B' ω') (Z ω')
    rw [h.1, h.2]
  have hcell : (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z = projFixedByStabilizer Z (a ⊞₂ entropyFiltration w.A.toGaussianGeometry B') := by
    unfold subInProof_30
    rw [FamImpl.projIdentity_3 _ B' Z hBZ]
    show projFixedByStabilizer Z (a ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B') = _
    rw [one_smul]
  have hDistGtToNNReal := (ArtinLSeries.MatrixDimDimData.distLeSqrt_3 w.A hU
    (fun b : Box Q => ((fun α => ((b α).val : ZMod (Q₂ α))) : Box Q₂)) ha hfaImpl ha₂ hSubmoduleMatrixGtAdd hd hip).2.2
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hH : ArithmeticProofFramework.ResidueGeometry.H B' ≤ sc.T ^ 2 := by
    rw [logIdentity_4 hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have realInProof_43 : Real.sqrt (ArithmeticProofFramework.ResidueGeometry.H B') ≤ sc.T :=
    calc Real.sqrt (ArithmeticProofFramework.ResidueGeometry.H B') ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt hH
      _ = sc.T := Real.sqrt_sq (by linarith)
  rw [hcell]
  refine hDistGtToNNReal.trans ?_
  have hpowImpl : sc.T ^ (2 * c₁ + 4) = (sc.T ^ c₁) ^ 2 * sc.T ^ 4 := by ring
  rw [hpowImpl]
  exact sqrtBound_57 hT (one_le_pow₀ coefficientNormInProof) (Real.sqrt_nonneg _) realInProof_43

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory
