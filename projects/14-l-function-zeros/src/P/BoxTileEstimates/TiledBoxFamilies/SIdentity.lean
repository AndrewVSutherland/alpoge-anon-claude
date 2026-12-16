module
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.SIdentity2
public import P.BoxTileEstimates.TiledBoxFamilies.BoxGt
public import P.BoxTileEstimates.TiledBoxFamilies.RangeIoiLeMatrix
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

theorem addLePow_244 {t h e o : ℝ} (c₁ : ℕ) (ht : 100 ≤ t) (listHeightLog : 0 ≤ h) (hh : h ≤ t ^ 2)
    (he : e ≤ (t ^ (2 * c₁ + 3))⁻¹) (ho : o ≤ (t ^ (2 * c₁ + 3))⁻¹) :
    e + √(2 * o + 2 * e * √h) ≤ (t ^ c₁)⁻¹ / 2 := by
  have ht0Impl : 0 < t := by linarith
  have ht1Impl : 1 ≤ t := by linarith
  have hx0 : 0 < (t ^ c₁)⁻¹ := by positivity
  have hx1 : (t ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1Impl)
  have hs0 : 0 < t⁻¹ := by positivity
  have hs1 : t⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0Impl.ne'
  have hε : (t ^ (2 * c₁ + 3))⁻¹ = (t ^ c₁)⁻¹ ^ 2 * t⁻¹ ^ 3 := by
    rw [show 2 * c₁ + 3 = c₁ * 2 + 3 by ring, pow_add, pow_mul, mul_inv, inv_pow, inv_pow]
  rw [hε] at he ho
  set x := (t ^ c₁)⁻¹ with hx
  set s := t⁻¹ with hs
  have hsq : √h ≤ t := by
    calc √h ≤ √(t ^ 2) := Real.sqrt_le_sqrt hh
      _ = t := Real.sqrt_sq ht0Impl.le
  have hsh := Real.sqrt_nonneg h
  have hε0 : 0 ≤ x ^ 2 * s ^ 3 := by positivity
  have hinImpl : 2 * o + 2 * e * √h ≤ (2 * x * s) ^ 2 := by
    have h1 : e * √h ≤ x ^ 2 * s ^ 3 * t := by
      calc e * √h ≤ x ^ 2 * s ^ 3 * √h := mul_le_mul_of_nonneg_right he hsh
        _ ≤ x ^ 2 * s ^ 3 * t := mul_le_mul_of_nonneg_left hsq hε0
    have h2 : x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 := by
      calc x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 * (s * t) := by ring
        _ = x ^ 2 * s ^ 2 := by rw [hst, mul_one]
    have h3 : x ^ 2 * s ^ 3 ≤ x ^ 2 * s ^ 2 := by
      have : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg x)
    nlinarith
  have oneLeExpExp : √(2 * o + 2 * e * √h) ≤ 2 * x * s := by
    calc √(2 * o + 2 * e * √h) ≤ √((2 * x * s) ^ 2) := Real.sqrt_le_sqrt hinImpl
      _ = 2 * x * s := Real.sqrt_sq (by positivity)
  have h4 : x ^ 2 * s ^ 3 ≤ x * s := by
    have hxs : 0 ≤ x * s := by positivity
    have : x * s ^ 2 ≤ 1 := by nlinarith
    calc x ^ 2 * s ^ 3 = (x * s) * (x * s ^ 2) := by ring
      _ ≤ (x * s) * 1 := mul_le_mul_of_nonneg_left this hxs
      _ = x * s := mul_one _
  have h5 : x * s ≤ x / 100 := by
    calc x * s ≤ x * (1 / 100) := mul_le_mul_of_nonneg_left hs1 hx0.le
      _ = x / 100 := by ring
  linarith

theorem sIdentity_54 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : UltrafilterTendstoAtTopRepData) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.AtTopMeasureCondition sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ParWidthFactorialBoundTestData c₀ sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      ArtinLSeriesCondition_2 e Q₂ (H * (g.β * sc.T) ^ c) 1 →
      FamilyOperations.CondSuccCondition (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N)
        (subInProof_30 e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N) ((sc.T ^ c₁)⁻¹ / 2) := by
  obtain ⟨isUnitComap, hcu⟩ := BoxOneLeSqrtTheory.sIdentity_40 hS (2 * c₁ + 3)
  obtain ⟨cf, hcf⟩ := BoxOneLeSqrtTheory.boxGt_5 hS (2 * c₁ + 3)
  refine ⟨max isUnitComap cf, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ hR₂ hQ₂ hLogIdentity_22 hMatrixBound Z hZImpl
  have hLeTransIdentity_123 : isUnitComap ≤ c := le_trans (le_max_left _ _) hc
  have hLeTransIdentity_145 : cf ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨B', hB', hIndepIdentity_4⟩ := isRatLeSqrt (Box Q) hZImpl.1
  have hBZ : IsUniformLocal (pairVariables B' Z) := indepIff.2 ⟨hB', hZImpl, hIndepIdentity_4⟩
  obtain ⟨D, hD, hIndepIffIdentity_13⟩ := isRatLeSqrt (Box Q₂) hBZ.1
  have hAdjoinMembership : IsUniformLocal (pairVariables D (pairVariables B' Z)) := indepIff.2 ⟨hD, hBZ, hIndepIffIdentity_13⟩
  have hU : IsUniformLocal fun o => (B' o, Z o, D o) :=
    IsUniformLocal.comp hAdjoinMembership (f := fun p : Box Q₂ × (Box Q × Box N) => (p.2.1, p.2.2, p.1))
      (uniqueApplySymmApply
        { toFun := fun p => (p.2.1, p.2.2, p.1), invFun := fun p => (p.2.2, p.1, p.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  let ι : Box Q → Box Q₂ := fun b α => ((b α).val : ZMod (Q₂ α))
  have hZModEqBy_10 : IsUniformLocal (pairVariables (fun o => D o + ι (B' o)) Z) := by
    obtain ⟨locB, -, hind⟩ := indepIff.1 (IsUniformLocal.addGt hAdjoinMembership (fun p => ι p.1))
    exact indepIff.2 ⟨locB, hZImpl, hind.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have hBox_11 : (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z =
      projFixedByStabilizer Z ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
        entropyFiltration w.A.toGaussianGeometry B') := by
    rw [subInProof_30, FamImpl.projIdentity_3 _ B' Z hBZ]
    show projFixedByStabilizer Z ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => B' o) = _
    rw [one_smul]
  have hBox_4 : (subInProof_30 e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z =
      projFixedByStabilizer Z ((famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (D o + ι (B' o)) (Z o)) ⊞₂
        entropyFiltration w.A.toGaussianGeometry (fun o => D o + ι (B' o))) := by
    rw [subInProof_30, FamImpl.projIdentity_3 _ _ Z hZModEqBy_10]
    show projFixedByStabilizer Z ((famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (D o + ι (B' o)) (Z o)) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => D o + ι (B' o)) = _
    rw [one_smul]
  have hX₁ : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := IsUniformLocal.comp hBZ boxGtZMod
  have hX₂ : IsUniformLocal fun o => zMod_2 (D o + ι (B' o)) (Z o) := IsUniformLocal.comp hZModEqBy_10 boxGtZMod
  have hfaImpl := IsFixedByStabilizer.mono ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).fix _ hX₁)
    (Z' := pairVariables B' Z) (fun _ _ h => by rw [show B' _ = B' _ from congrArg Prod.fst h,
      show Z _ = Z _ from congrArg Prod.snd h])
  have hSubmoduleMatrixGtAdd := IsFixedByStabilizer.mono ((famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).fix _ hX₂)
    (Z' := pairVariables (fun o => D o + ι (B' o)) Z) (fun _ _ h => by
      rw [show D _ + ι (B' _) = D _ + ι (B' _) from congrArg Prod.fst h, show Z _ = Z _ from congrArg Prod.snd h])
  have hd := hcu c hLeTransIdentity_123 w sc g hR hG e st m l L q₀ N Q H hsetImpl J u hu sc₂ Q₂ J₂ hω hn hlo hY hT he hG₂ hτ
    (max isUnitComap cf) (le_max_left _ _) hR₂ hQ₂ hLogIdentity_22 hMatrixBound B' Z D hU
  have hip := hcf c hLeTransIdentity_145 w sc g hR hG e st m l L q₀ N Q H hsetImpl J u hu B' Z hBZ
  have hs := ArtinLSeries.MatrixDimDimData.distLeSqrt_3 w.A hU ι ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).mean _ hX₁) hfaImpl
    ((famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).mean _ hX₂) hSubmoduleMatrixGtAdd hd hip
  have hHZ := CardLeCardPiTheory.logIdentity_68 hZImpl
  have independentInProof_2 := CardLeCardPiTheory.logIdentity_68 hB'
  have haddImpl := CardLeCardPiTheory.addLePow_37 hsetImpl hZImpl hB'
  have inlInr : 0 ≤ ∑ α, Real.log (N α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  have hAevalGtElim : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  rw [hBox_11, hBox_4]
  refine hs.2.1.trans (addLePow_244 c₁ sc.tEqLeSelfPowLe ?_ ?_ le_rfl le_rfl)
  · rw [independentInProof_2]; exact hAevalGtElim
  · rw [hHZ] at haddImpl; linarith

end ArtinLSeries.BoxTileEstimates
