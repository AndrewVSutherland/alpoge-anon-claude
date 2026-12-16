module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.GaloisReductionEstimates.LiftingModels.HuMove

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PiSplitAtMulSemiringActionTheory

theorem spanEqMatrix_3 (E : LocalResolutionData L) {n n' : E.w.W.M.F} (h : L2Filtration.IsOpposite n n') {σ : Type} (s : Finset σ)
    (u : σ → E.w.W.M.F) (hu : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps n n' (u i)) :
    L2Filtration.PairingsCancelOnSteps n n' (boxSum s u) ∧ conePairing n (boxSum s u) = ∑ i ∈ s, conePairing n (u i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  have hl : ∀ i ∈ s.toList, L2Filtration.PairingsCancelOnSteps n n' (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact ⟨h.constInProof_4 0, by simp⟩
  | cons a l ih =>
    obtain ⟨hk, hip⟩ := ih fun i hi => hl i (by simp [hi])
    have ha := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.stepInProof ha hk, by rw [h.matrixIdentity_15 ha hk, hip]⟩

theorem matrixLePow_41 (k : ℕ) (E : LocalResolutionData L) (hE : E.SubringLamCondition (k + 8)) {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L}
    (ha : E.MatrixPosCardBitsData m a q) {X : MixedSampleSpace → expIdentity E.w.D q} (hX : IsUniformLocal X) :
    conePairing (E.ℛ.fractionRingAlgebraMap a q X) (entropyFiltration E.w.W X) ≤ rangeIoi_6 m a + (E.Z ^ k)⁻¹ := by
  have hcR : k + 8 ≤ E.matrixInProof_11 := hE.1
  have hT : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨ha.1, ha.2.1, E.g, E.logBound, E.hMulLeB, ha.2.2.2.1⟩
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixHsupp E.ℛ (by omega) (by omega) hT ha.2.2.2.2 hX
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hExpIdentity_3 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hE.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have he0 := E.sc.valuePos
  have h3 : E.sc.e * E.sc.T ^ E.matrixInProof_11 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h2 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT _
  have h5 : E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ 1 :=
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ k := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.matrixInProof_11 := by gcongr
      _ ≤ 1 := h3
  have key : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact h5
  have := (abs_le.1 h1).2
  linarith

theorem matrixIdentity_1115 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (hJImpl : E.LocalResolutionDataCondition X) (x : ι) :
    ∃ n : E.w.W.M.F, QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W (X x)) ∧ QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData n ∧
      L2Filtration.IsOpposite (entropyFiltration E.w.W (X x)) n ∧ ∀ a : ι → MeasurableBddAboveCarrier L, (∀ z, E.MatrixPosCardBitsData m (a z) (q z)) →
        L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W (X x)) n (E.spanUniv a q X) ∧
        conePairing (entropyFiltration E.w.W (X x)) (E.spanUniv a q X) = conePairing (entropyFiltration E.w.W (X x)) (E.ℛ.fractionRingAlgebraMap (a x) (q x) (X x)) := by
  set Z' : MixedSampleSpace → ∀ z : {z // z ≠ x}, expIdentity E.w.D (q z) := fun o z => X z o with hZ'
  have hP : IsUniformLocal (pairVariables (X x) Z') :=
    ExportDependsOnTheory.submoduleIndep hJImpl (Equiv.piSplitAt x (fun z => expIdentity E.w.D (q z)))
  have singleInProof_50 : ∀ z, IsUniformLocal (X z) := fun z => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X)).1 hJImpl).1 z
  have hLoc : Loc (X x) := (singleInProof_50 x).1
  have hF : QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W (X x)) := QuantitativeImpl.setoidKer_2 hLoc
  obtain ⟨n, hn, ho, realInProof_48, hValuationIdentity_9⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hP (1 : ℝ≥0)
  simp only [one_smul] at ho realInProof_48 hValuationIdentity_9
  have overIndep_2 : ArithmeticProofFramework.ResidueGeometry.Indep (X x) Z' := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.pEqZero hP
  refine ⟨n, hF, hn, ho, fun a ha => ?_⟩
  have hT : ∀ z, lamInProof E.w E.sc E.matrixInProof_11 E.B m (a z) := fun z =>
    ⟨(ha z).1, (ha z).2.1, E.g, E.logBound, E.hMulLeB, (ha z).2.2.2.1⟩
  have hfix : ∀ z, IsFixedByStabilizer (X z) (E.ℛ.fractionRingAlgebraMap (a z) (q z) (X z)) := fun z =>
    E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (singleInProof_50 z)
  have hN : ∀ z, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a z) (q z) (X z)) := fun z =>
    E.ℛ.topInProof_2 (X z) (hT z) (ha z).2.2.2.2 (singleInProof_50 z)
  have hSubmoduleMatrixIdentity_82 : ∀ z (hz : z ≠ x), IsFixedByStabilizer Z' (E.ℛ.fractionRingAlgebraMap (a z) (q z) (X z)) := fun z hz =>
    (hfix z).mono (fun o o' h => congrFun h ⟨z, hz⟩)
  have hk : ∀ z, L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W (X x)) n (E.ℛ.fractionRingAlgebraMap (a z) (q z) (X z)) := by
    intro z
    by_cases hz : z = x
    · subst hz; exact realInProof_48 _ (hfix z)
    · exact hValuationIdentity_9 _ (hN z) (hSubmoduleMatrixIdentity_82 z hz)
  have prodMulDistribHprod := spanEqMatrix_3 E ho Finset.univ (fun z => E.ℛ.fractionRingAlgebraMap (a z) (q z) (X z)) (fun z _ => hk z)
  refine ⟨prodMulDistribHprod.1, ?_⟩
  rw [show E.spanUniv a q X = boxSum Finset.univ (fun z => E.ℛ.fractionRingAlgebraMap (a z) (q z) (X z)) from rfl, prodMulDistribHprod.2]
  rw [Finset.sum_eq_single x]
  · intro z _ hz
    have h2 := ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.matrixIdentity_182 E.w.toSubmoduleMaskElimMaskData overIndep_2 (a := entropyFiltration E.w.W (X x)) (a' := 0) (b := 0)
      (b' := E.ℛ.fractionRingAlgebraMap (a z) (q z) (X z)) ⟨submoduleMatrix_3 hLoc, hF.topInProof_2⟩
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData (X x)) (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData Z')
      ⟨hSubmoduleMatrixIdentity_82 z hz, hN z⟩
    simpa using h2
  · intro h; exact absurd (Finset.mem_univ x) h

end PiSplitAtMulSemiringActionTheory

open Classical in
theorem localResolutionDataNeZero_10 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ toExtInProof oneLeMulOfOneLeOfOneLe : E.w.W.M.F,
      QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W (X x)) ∧ QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData toExtInProof ∧
      QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W (X y)) ∧ QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData oneLeMulOfOneLeOfOneLe ∧
      L2Filtration.IsOpposite (entropyFiltration E.w.W (X x)) toExtInProof ∧ L2Filtration.IsOpposite (entropyFiltration E.w.W (X y)) oneLeMulOfOneLeOfOneLe ∧
      L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W (X x)) toExtInProof (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X) ∧ L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W (X x)) toExtInProof (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X) ∧
      L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W (X y)) oneLeMulOfOneLeOfOneLe (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X) ∧ L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W (X y)) oneLeMulOfOneLeOfOneLe (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X) ∧
      conePairing (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X) (entropyFiltration E.w.W (X x)) ≤ rangeIoi_6 m (E.idealInclusion (F (i + 1))) + (E.Z ^ k)⁻¹ ∧
      conePairing (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X) (entropyFiltration E.w.W (X y)) ≤ rangeIoi_6 m (E.idealInclusion (F i)) + (E.Z ^ k)⁻¹ ∧
      conePairing (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X) (entropyFiltration E.w.W (X x)) ≤ rangeIoi_6 m (E.idealInclusion (F' j)) + (E.Z ^ k)⁻¹ ∧
      conePairing (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X) (entropyFiltration E.w.W (X y)) ≤ rangeIoi_6 m (E.idealInclusion (F' (j + 1))) + (E.Z ^ k)⁻¹ := by

  intro κ k
  refine ⟨k + 8, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _hι hm1 realInProof_34 hmn _hr hF hF' hFInProof_7 hxy htx intermediateFieldAdjoin_54 hle decompositionMonoidInProof
    hSNonneg mulSemiringActionInProof_9 mulSemiringActionInProof_3 mulSemiringActionInProof_5 actInProof_38 hAdm hJImpl mulSemiringActionInProof_4 mulSemiringActionInProof_7 mulSemiringActionInProof_6 mulSemiringActionInProof_2 mulSemiringActionInProof_8
  have hIdealInclusionIdentity_4 : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => hF.2.2 _ (hle z).1 τ j), hAdm z⟩
  have hIdealInclusionEqBy_4 : ∀ z, E.MatrixPosCardBitsData m (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y z) (q z) := by
    intro z
    have hG : ∀ w, E.MatrixPosCardBitsData m (E.idealInclusion (F' (t w).2)) (q z) := fun w =>
      ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => hF'.2.2 _ (hle w).2 τ j), hAdm z⟩
    unfold artinLSeriesLocalResolutionData_5
    split_ifs <;> exact hG _
  have hXLeExp : ∀ z, IsUniformLocal (X z) := fun z => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X)).1 hJImpl).1 z
  obtain ⟨toExtInProof, hpX, hNLeX, hPrimrecSuccEqZero_7, hX⟩ := PiSplitAtMulSemiringActionTheory.matrixIdentity_1115 E m q X hJImpl x
  obtain ⟨oneLeMulOfOneLeOfOneLe, hSubLeMul, logInProof_151, hAboveEqAboveBound, hY⟩ := PiSplitAtMulSemiringActionTheory.matrixIdentity_1115 E m q X hJImpl y
  obtain ⟨hMulSemiringAction_5, hMulSemiringAction_6⟩ := hX _ hIdealInclusionIdentity_4
  obtain ⟨hMulSemiringAction, hMulSemiringAction_2⟩ := hX _ hIdealInclusionEqBy_4
  obtain ⟨hMulSemiringAction_3, hMulSemiringAction_4⟩ := hY _ hIdealInclusionIdentity_4
  obtain ⟨hMulSemiringAction_8, hMulSemiringAction_7⟩ := hY _ hIdealInclusionEqBy_4
  refine ⟨toExtInProof, oneLeMulOfOneLeOfOneLe, hpX, hNLeX, hSubLeMul, logInProof_151, hPrimrecSuccEqZero_7, hAboveEqAboveBound, hMulSemiringAction_5, hMulSemiringAction, hMulSemiringAction_3, hMulSemiringAction_8, ?_, ?_, ?_, ?_⟩
  · rw [RadialMetricAction.matrixIdentity, hMulSemiringAction_6, RadialMetricAction.matrixIdentity]
    have := PiSplitAtMulSemiringActionTheory.matrixLePow_41 k E hE (hIdealInclusionIdentity_4 x) (hXLeExp x)
    simpa [htx] using this
  · rw [RadialMetricAction.matrixIdentity, hMulSemiringAction_4, RadialMetricAction.matrixIdentity]
    have := PiSplitAtMulSemiringActionTheory.matrixLePow_41 k E hE (hIdealInclusionIdentity_4 y) (hXLeExp y)
    simpa [intermediateFieldAdjoin_54] using this
  · rw [RadialMetricAction.matrixIdentity, hMulSemiringAction_2, RadialMetricAction.matrixIdentity]
    have := PiSplitAtMulSemiringActionTheory.matrixLePow_41 k E hE (hIdealInclusionEqBy_4 x) (hXLeExp x)
    simpa [artinLSeriesLocalResolutionData_5, intermediateFieldAdjoin_54] using this
  · rw [RadialMetricAction.matrixIdentity, hMulSemiringAction_7, RadialMetricAction.matrixIdentity]
    have := PiSplitAtMulSemiringActionTheory.matrixLePow_41 k E hE (hIdealInclusionEqBy_4 y) (hXLeExp y)
    simpa [artinLSeriesLocalResolutionData_5, Ne.symm hxy, htx] using this

end ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory

end
