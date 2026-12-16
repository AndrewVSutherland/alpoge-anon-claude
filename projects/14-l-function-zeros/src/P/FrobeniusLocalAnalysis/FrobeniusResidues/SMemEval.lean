module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CoeffIdentityGt
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataSubmodule
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MvPolynomialIffMatrix
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataSubmodule2
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.APropTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanLeCard {R : Type*} [MetricSpace R] [RadialMetricAction R] [IsCompleteCAT0 R] (x y : R) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := distBound x y (0 : R) 0
  have h0 : (0 : R) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem differentialEqAevalAeval {R : Type*} [MetricSpace R] [RadialMetricAction R] [IsCompleteCAT0 R] (A A'' U B B' metricSpaceA : R) (δ N : ℝ)
    (hU : dist U B ≤ δ) (hA : dist A A'' ≤ δ) (hK : conePairing A'' B ≤ conePairing A'' B' + δ) (hB' : dist metricSpaceA B' ≤ δ)
    (hAuxBnd : radius A ≤ N) (powBoundInProof_14 : radius B ≤ N) (hNBound_12 : radius B' ≤ N) :
    conePairing A U ≤ conePairing A metricSpaceA + δ * (1 + 4 * N) := by
  have f1 := (abs_le.1 (RadialMetricAction.matrixLeDist_2 A U B)).2
  have f2 := (abs_le.1 (RadialMetricAction.matrixLeDist_2 B A A'')).2
  have f3Impl := (abs_le.1 (RadialMetricAction.matrixLeDist_2 B' A'' A)).2
  have f4 := (abs_le.1 (RadialMetricAction.matrixLeDist_2 A B' metricSpaceA)).2
  rw [RadialMetricAction.matrixIdentity B A, RadialMetricAction.matrixIdentity B A''] at f2
  rw [RadialMetricAction.matrixIdentity B' A'', RadialMetricAction.matrixIdentity B' A] at f3Impl
  have g1 : radius A * dist U B ≤ N * δ := mul_le_mul hAuxBnd hU dist_nonneg ((RadialMetricAction.valueNonneg A).trans hAuxBnd)
  have g2 : radius B * dist A A'' ≤ N * δ := mul_le_mul powBoundInProof_14 hA dist_nonneg ((RadialMetricAction.valueNonneg B).trans powBoundInProof_14)
  have continuousLinearMapInProof : radius B' * dist A'' A ≤ N * δ :=
    mul_le_mul hNBound_12 (by rw [dist_comm]; exact hA) dist_nonneg ((RadialMetricAction.valueNonneg B').trans hNBound_12)
  have subgroupInProof_2 : radius A * dist B' metricSpaceA ≤ N * δ :=
    mul_le_mul hAuxBnd (by rw [dist_comm]; exact hB') dist_nonneg ((RadialMetricAction.valueNonneg A).trans hAuxBnd)
  linarith

theorem logLeMax {Z : ℝ} (hZImpl : 100 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 3))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1))) ≤ (Z ^ k)⁻¹ := by
  have hZ0 : 0 < Z := by linarith
  have h1 : Z ≤ Z ^ (κ + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (κ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 1 ≤ Z ^ (κ + 1) := le_trans (by linarith) h1
  have hZ2 : (13 : ℝ) ≤ Z ^ 2 := by nlinarith
  have h3 : Z ^ (κ + 1) * 13 ≤ Z ^ (κ + 1) * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hW : 1 + 4 * (2 * Z + Z ^ (κ + 1)) ≤ Z ^ (κ + 1) * Z ^ 2 := by linarith
  have hpowImpl : Z ^ (k + κ + 3) = Z ^ k * (Z ^ (κ + 1) * Z ^ 2) := by ring
  rw [hpowImpl]
  have hpos : 0 < Z ^ (κ + 1) * Z ^ 2 := by positivity
  have hk : 0 < Z ^ k := by positivity
  have injectivePos_2 := hpos.ne'
  have hk' := hk.ne'
  calc (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1)))
      ≤ (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (Z ^ (κ + 1) * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (Z ^ k)⁻¹ := by field_simp

theorem sMemEval : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : MeasurableBddAboveCarrier L) (a b : ν → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (T : ν → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m a₁ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m a₀ (E.P ^ e) → E.MatrixPosCardBitsData m a₀ (E.P ^ e * E.Υ ^ 4) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.MatrixPosCardBitsData m (a z) (E.P ^ e)) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ a₁ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ a₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (a z)) →
      (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => (X ω, Y ω, fun z => T z ω)) →
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap a₀ _ Y ⊞₂ E.spanUniv a (fun _ => E.P ^ e) T))
               (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ Y ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) ≤
        conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap a₀ _ Y ⊞₂ E.spanUniv a (fun _ => E.P ^ e) T))
          (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap s₁ _ Y ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, hSt⟩ := star (L := L) κ (k + κ + 3)
  obtain ⟨k₂, c₂, hR⟩ := NatCastSelfHJTheory.localResolutionDataSubmodule_3 (L := L) κ (k + κ + 3)
  obtain ⟨c₃, hK⟩ := HuUTheory.mvPolynomialIffMatrix (L := L) κ (k + κ + 3)
  obtain ⟨c₄, hN1⟩ := powBoundInProof_44 (L := L)
  obtain ⟨diagonalInProof_6, hNsImpl⟩ := powBoundInProof_42 (L := L) κ
  refine ⟨max k₁ k₂, c₁ + c₂ + c₃ + c₄ + diagonalInProof_6, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X Y T hν hr hreImpl hs aInProof_19 aInProof_17 aInProof_14 aInProof_6 aInProof_7 fs₁ aInProof_21 aInProof_12 fa fb
    rbInProof_2 aInProof_23 rs₀ rs₁ aevalMemSubmodule normLeC aInProof_25 maxInProof_124 aInProof_22 hU
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (by omega)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (by omega)
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (by omega)
  have hMonoIdentity_4 : E.SubringLamCondition c₄ := hE.mono (by omega)
  have hMonoIdentity_63 : E.SubringLamCondition diagonalInProof_6 := hE.mono (by omega)
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hl₁ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ1 (le_max_left _ _))
  have hl₂ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₂)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ1 (le_max_right _ _))
  have m₁ : ∀ s, E.NeZeroSubmoduleCondition m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.NeZeroSubmoduleCondition m r (E.Z ^ k₁)⁻¹ s :=
    fun s h => NeZeroSubmoduleCondition.mono le_rfl le_rfl hl₁ h
  have m₂ : ∀ s, E.NeZeroSubmoduleCondition m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.NeZeroSubmoduleCondition m r (E.Z ^ k₂)⁻¹ s :=
    fun s h => NeZeroSubmoduleCondition.mono le_rfl le_rfl hl₂ h
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have naturalInProof_47 := RightInvLeftInvTheory.submoduleIndepToFunGt_3 hH
  have pairInProof_27 := RingHomSurjectiveAddMulDivLeftTheory.coeffIdentityGt E r e X Y H T hreImpl naturalInProof_47
  have hUV : IsUniformLocal (fun ω => (X ω, E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) := by
    have h1 := ExportDependsOnTheory.submoduleIndep pairInProof_27
      ({ toFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         invFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         left_inv := fun p => by simp
         right_inv := fun p => by simp } :
        expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → expIdentity E.w.D (E.P ^ e)) ≃
          expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → expIdentity E.w.D (E.P ^ e)))
    convert h1 using 1
    funext ω
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    show _ = E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X ω j - (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    simp [LocalResolutionData.coeffIdentity]
  have eqvInProof_51 : IsUniformLocal X := ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have logInProof_158 := ExportDependsOnTheory.submoduleHASubmodule (E := X) (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have setoidInProof_20 : IsUniformLocal Y := ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω (z : ν) => T z ω) logInProof_158
  have inlInr_34 : ∀ z, IsUniformLocal (T z) := (iffCardSubmoduleIndep.1 (ExportDependsOnTheory.submoduleHASubmodule (E := Y) (E' := fun ω (z : ν) => T z ω) logInProof_158)).1
  have hRangeEqZMod : IsUniformLocal (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω (z : ν) => T z ω)
      (ExportDependsOnTheory.submoduleHASubmodule (E := X) (E' := fun ω => (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) hUV)
  have submoduleInProof_74 : IsUniformLocal (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω (z : ν) => T z ω) (ExportDependsOnTheory.submoduleHASubmodule (E := X) pairInProof_27)
  have n1 : ∀ (q : ℕ) [NeZero q] (s : MeasurableBddAboveCarrier L) (W : MixedSampleSpace → expIdentity E.w.D q), E.MatrixPosCardBitsData m s q → IsUniformLocal W →
      radius (E.ℛ.fractionRingAlgebraMap s q W) ≤ E.Z := by
    intro q _ s W hf hw
    exact (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) hZ0 two_ne_zero).1 (hN1 E hMonoIdentity_4 m q s W hf hw)
  have toNNRealSubmodule : ∀ x₁ x₂ x₃ : E.w.W.M.F, radius x₁ ≤ E.Z → radius x₂ ≤ E.Z → radius x₃ ≤ E.Z ^ (κ + 1) →
      radius (E.S.polynomialIdentity (x₁ ⊞₂ x₂ ⊞₂ x₃)) ≤ 2 * E.Z + E.Z ^ (κ + 1) := by
    intro x₁ x₂ x₃ h₁ h₂ h₃
    have hn : radius (E.S.polynomialIdentity (x₁ ⊞₂ x₂ ⊞₂ x₃)) = radius (x₁ ⊞₂ x₂ ⊞₂ x₃) := (E.S.res.resIdentity_2 _).2
    rw [hn]
    have := spanLeCard (x₁ ⊞₂ x₂) x₃
    have := spanLeCard x₁ x₂
    linarith
  have hInlInrIdentity_13 := hNsImpl E hMonoIdentity_63 m a (fun _ => E.P ^ e) T hν fa inlInr_34
  have hInlInrIdentity_6 := hNsImpl E hMonoIdentity_63 m b (fun _ => E.P ^ e) T hν fb inlInr_34
  have hd : dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ Y ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
      (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂
        E.spanUniv b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ (k + κ + 3))⁻¹ :=
    (hSt E hCoeffMemExpBound m r e s₀ s₁ b X Y H T hν hr hreImpl hs aInProof_6 aInProof_7 aInProof_21 aInProof_12 fb (m₁ _ rs₀) (m₁ _ rs₁)
      (fun z => m₁ _ (normLeC z)) aInProof_25 aInProof_22 naturalInProof_47).1
  have hA := hR E monicInProof_35 m r e a₁ a₀ a X Y H T hν hr hreImpl aInProof_19 aInProof_17 aInProof_14 fa (m₂ _ rbInProof_2) (m₂ _ aInProof_23)
    (fun z => m₂ _ (aevalMemSubmodule z)) aInProof_25 maxInProof_124 aInProof_22 naturalInProof_47
  have hB := hR E monicInProof_35 m r e s₀ s₁ b X Y H T hν hr hreImpl aInProof_7 fs₁ aInProof_12 fb (m₂ _ rs₀) (m₂ _ rs₁)
    (fun z => m₂ _ (normLeC z)) aInProof_25 maxInProof_124 aInProof_22 naturalInProof_47
  have hKEqPeriodPair := hK E hMonoIdentity m r e a₁ a₀ s₁ s₀ a b X (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) T hν hr hreImpl aInProof_19 aInProof_14
    aInProof_12 aInProof_7 fa fb aInProof_25 maxInProof_124 aInProof_22 hUV
  rw [boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap s₁ _ (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4))) (E.ℛ.fractionRingAlgebraMap s₀ _ X)] at hKEqPeriodPair
  have key := differentialEqAevalAeval _ _ _ _ _ _ _ (2 * E.Z + E.Z ^ (κ + 1)) hd hA hKEqPeriodPair hB
    (toNNRealSubmodule _ _ _ (n1 _ _ _ aInProof_19 eqvInProof_51) (n1 _ _ _ aInProof_17 setoidInProof_20) hInlInrIdentity_13)
    (toNNRealSubmodule _ _ _ (n1 _ _ _ aInProof_12 submoduleInProof_74) (n1 _ _ _ aInProof_7 eqvInProof_51) hInlInrIdentity_6)
    (toNNRealSubmodule _ _ _ (n1 _ _ _ aInProof_7 eqvInProof_51) (n1 _ _ _ aInProof_12 hRangeEqZMod) hInlInrIdentity_6)
  have := logLeMax hZImpl k κ
  linarith

end ArtinLSeries.LocalResolutionData.APropTheory

end
