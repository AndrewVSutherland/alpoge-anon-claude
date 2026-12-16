module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.WeightFamilyBounds.SpanRangeLePow
public import P.PrimeDigitModels.FibDistanceBounds.SpanRangeIdentity
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.LogMeasureWeights.WeightFamilyBounds.DistEqFinrankZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {IsSymmSubCondition : PrimePowerFiltrationSystem D} {n : ℕ}
  {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset MixedAlphabetIndex}
  {G : Subgroup mixedRenamingGroup} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η specCommRingCat_9 ζ : ℝ}

theorem subfieldZMod :
    onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  show OnePoint.map (algebraMap (ZMod p) (PrimeFieldClosure p)) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp only [OnePoint.map]
  exact congrArg Option.some (map_zero _)

omit [W.IsDense] in
theorem zModEqSpanRange (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) :
    labSpanRange IsSymmSubCondition n a c E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = spanRange IsSymmSubCondition n a E₁ ⊞₂ spanRange IsSymmSubCondition n c E₂ := by
  have h : onePointZMod (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω
    show E₁ ω + (((0 : ZMod p).val : ℕ) : ZMod (p ^ n)) * E₂ ω = E₁ ω
    simp
  show spanRange IsSymmSubCondition n a (onePointZMod E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) ⊞₂
    spanRange IsSymmSubCondition n c (onePointZMod_2 E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) = _
  rw [h]
  rfl

theorem spanRangeLePow_2 (F : SubmoduleZModLamOnePointData_2 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η specCommRingCat_9 ζ) :
    radius (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136) ≤ 6 * M ^ 2 := by
  have hb := measurableConditionToNNReal F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine spanRangeLePow IsSymmSubCondition F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.valuationIdentity_2
  · have := (lamBound_9 F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (lamBound_9 F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (ZeroFreeHalfPlane.toNNRealInProof_3 e om i μ : ℝ) ≤ 4 * M
    linarith

theorem lamLePow_2 (F : SubmoduleZModLamOnePointData_2 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η specCommRingCat_9 ζ) :
    cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om) ≤ 36 * M ^ 4 := by
  have hb := measurableConditionToNNReal F.hyps
  have h := Cone.MvPolynomialPolynomialConstBallData.powEqAdd IsSymmSubCondition (a := toNNRealLam t lam e om) (c := toNNRealInProof_7 e om) hb.1 hb.2 F.valuationIdentity_2
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [zModEqSpanRange] at h
  have h6Impl := spanRangeLePow_2 F
  have h0 := valueNonneg (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136)
  rw [← h]
  calc radius (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem edgesEq (g : mixedRenamingGroup) : (⟨g, I₀⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W = g • negCoordinateFiltration W I₀ := rfl

theorem toNNRealIdentity_14 (he : 0 ≤ e) : (SpaceIsCompactCondition.polynomialMvPolynomial e).toNNReal = 1 / 2 + e.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by unfold SpaceIsCompactCondition.polynomialMvPolynomial; positivity)]
  simp [SpaceIsCompactCondition.polynomialMvPolynomial, Real.coe_toNNReal _ he]

theorem distLeMul_32 (F : SubmoduleZModLamOnePointData_2 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η specCommRingCat_9 ζ)
    (θ : (Bool × Fin H') × G) (Z : W.M.F) (hZImpl : dist (entropyFiltration W (submoduleInProof_96 Y N' (CoprimeCardCondition.existsIdealMvPolynomial Y H' θ.1))) Z ≤ η) :
    dist (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G θ)
      (t.toNNReal • ((spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : mixedRenamingGroup) • negCoordinateFiltration W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold toNNRealInProof_8
  rw [RadialMetricAction.distIdentity, Real.coe_toNNReal _ (by linarith)]
  have h1 := distBound (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W (submoduleInProof_96 Y N' (CoprimeCardCondition.existsIdealMvPolynomial Y H' θ.1)))
    ((1 / 2 + e.toNNReal) • ((θ.2 : mixedRenamingGroup) • negCoordinateFiltration W I₀)) (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : mixedRenamingGroup) • negCoordinateFiltration W I₀))
  have h2 := distBound (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136) (entropyFiltration W (submoduleInProof_96 Y N' (CoprimeCardCondition.existsIdealMvPolynomial Y H' θ.1))) (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136) Z
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem distLeMul_16 (F : SubmoduleZModLamOnePointData_2 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η specCommRingCat_9 ζ)
    (θ : (Bool × Fin H') × G) :
    ∃ y : W.M.F, SubmoduleMatrixSubmoduleSize y ∧ dist (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G θ)
      (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n)
          (fun o => submoduleZMod_135 o + ((CoprimeCardCondition.existsIdealMvPolynomial Y H' θ.1 : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136) ⊞₂ y) ⊞₂
        (SpaceIsCompactCondition.polynomialMvPolynomial e).toNNReal • (⟨(θ.2 : mixedRenamingGroup), I₀⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W)) ≤ t * η := by
  have hom : MeasurableCondition n om := by
    refine Cone.CoeMaxCoeMinTheory.measurableCondition_4 F.hyps.of_applyInProof ?_
    have h1 := F.hyps.hNBound
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.valuePos; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [edgesEq, toNNRealIdentity_14 F.hyps.valuePos.le]
  have hRangeBoundLeY : (p : ℤ) - Y ≤ H' := by
    have h1 : (p : ℝ) - Y ≤ H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.hSubLeMul]
    exact_mod_cast h1
  have hYLeP : (Y : ℤ) ≤ p := by exact_mod_cast F.hYLeP
  have hj := θ.1.2.isLt
  rcases hb : θ.1.1 with _ | _
  · have hvImpl : CoprimeCardCondition.existsIdealMvPolynomial Y H' θ.1 = (θ.1.2 : ℤ) + 1 := by simp [CoprimeCardCondition.existsIdealMvPolynomial, hb]
    obtain ⟨AlgebraicNumbersMatrixIntermediate⟩ := F.edges ((θ.1.2 : ℤ) + 1) (abs_le.mpr ⟨by    omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc AlgebraicNumbersMatrixIntermediate.submoduleZMod_13 := AlgebraicNumbersMatrixIntermediate.submoduleZModGt_3.1.1.comp Prod.snd
    refine ⟨entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_13, (submoduleMatrix_3 hl).impMono hl, ?_⟩
    rw [hvImpl, ← (AlgebraicNumbersMatrixIntermediate.spanRangeIdentity_12 IsSymmSubCondition F.hw hom F.valuationIdentity_2).1, spanRangeIdentity_11 IsSymmSubCondition F.valuationIdentity_2 hom]
    exact distLeMul_32 F θ _ (by rw [hvImpl]; exact AlgebraicNumbersMatrixIntermediate.isOpenMemTarget)
  · have hvImpl : CoprimeCardCondition.existsIdealMvPolynomial Y H' θ.1 = (Y : ℤ) + θ.1.2 + 1 - p + p := by simp [CoprimeCardCondition.existsIdealMvPolynomial, hb]
    obtain ⟨AlgebraicNumbersMatrixIntermediate⟩ := F.edges ((Y : ℤ) + θ.1.2 + 1 - p) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc AlgebraicNumbersMatrixIntermediate.submoduleZMod_44 := AlgebraicNumbersMatrixIntermediate.submoduleZModGt_3.2.1.comp Prod.snd
    have prodMulDistribHprod := (AlgebraicNumbersMatrixIntermediate.spanRangeIdentity_12 IsSymmSubCondition F.hw hom F.valuationIdentity_2).2
    have valuationAlgebraMap_5 := AlgebraicNumbersMatrixIntermediate.valuationIff_2
    refine ⟨entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_44, (submoduleMatrix_3 hl).impMono hl, ?_⟩
    rw [hvImpl, ← prodMulDistribHprod, spanRangeIdentity_11 IsSymmSubCondition F.valuationIdentity_2 hom]
    exact distLeMul_32 F θ _ (by rw [hvImpl]; exact valuationAlgebraMap_5)

end ZeroFreeHalfPlane
