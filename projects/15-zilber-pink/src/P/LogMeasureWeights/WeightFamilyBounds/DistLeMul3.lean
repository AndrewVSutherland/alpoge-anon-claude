module
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.WeightFamilyBounds.DistLeMul2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {IsSymmSubCondition : PrimePowerFiltrationSystem D} {n : ℕ}
  {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset MixedAlphabetIndex}
  {G : Subgroup mixedRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → MixedSampleSpace → ℤ} {ε₁ δ' δ M η specCommRingCat_9 ζ ρ : ℝ}

theorem spanRangeLePow_2 (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) :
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

theorem lamLePow_2 (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) :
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

theorem distLeMul_32 (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) (θ : Θ × G) (Z : W.M.F) (hZImpl : dist (entropyFiltration W (Lv (ν θ.1))) Z ≤ η) :
    dist (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • ((spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : mixedRenamingGroup) • negCoordinateFiltration W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold toNNRealInProof_8
  rw [RadialMetricAction.distIdentity, Real.coe_toNNReal _ (by linarith)]
  have h1 := distBound (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W ((Lv ∘ ν) θ.1))
    ((1 / 2 + e.toNNReal) • ((θ.2 : mixedRenamingGroup) • negCoordinateFiltration W I₀)) (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : mixedRenamingGroup) • negCoordinateFiltration W I₀))
  have h2 := distBound (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136) (entropyFiltration W ((Lv ∘ ν) θ.1)) (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136) Z
  have hZ' : dist (entropyFiltration W ((Lv ∘ ν) θ.1)) Z ≤ η := hZImpl
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem distLeMul_16 (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) (θ : Θ × G) :
    ∃ y : W.M.F, SubmoduleMatrixSubmoduleSize y ∧ dist (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n)
          (fun o => submoduleZMod_135 o + ((sl (ν θ.1) : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136) ⊞₂ y) ⊞₂
        (SpaceIsCompactCondition.polynomialMvPolynomial e).toNNReal • (⟨(θ.2 : mixedRenamingGroup), I₀⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W)) ≤ t * η := by
  have hom : MeasurableCondition n om := by
    refine Cone.CoeMaxCoeMinTheory.measurableCondition_4 F.hyps.of_applyInProof ?_
    have h1 := F.hyps.hNBound
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.valuePos; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [edgesEq, toNNRealIdentity_14 F.hyps.valuePos.le]
  obtain ⟨v, L', h⟩ := F.lifts.submoduleInProof_187 θ.1
  rcases h with ⟨hvImpl, ⟨AlgebraicNumbersMatrixIntermediate⟩⟩ | ⟨hvImpl, ⟨AlgebraicNumbersMatrixIntermediate⟩⟩
  · have hl : Loc AlgebraicNumbersMatrixIntermediate.submoduleZMod_13 := AlgebraicNumbersMatrixIntermediate.submoduleZModGt_3.1.1.comp Prod.snd
    refine ⟨entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_13, (submoduleMatrix_3 hl).impMono hl, ?_⟩
    rw [← hvImpl, ← (AlgebraicNumbersMatrixIntermediate.spanRangeIdentity_12 IsSymmSubCondition F.hw hom F.valuationIdentity_2).1, spanRangeIdentity_11 IsSymmSubCondition F.valuationIdentity_2 hom]
    exact distLeMul_32 F θ _ AlgebraicNumbersMatrixIntermediate.isOpenMemTarget
  · have hl : Loc AlgebraicNumbersMatrixIntermediate.submoduleZMod_44 := AlgebraicNumbersMatrixIntermediate.submoduleZModGt_3.2.1.comp Prod.snd
    refine ⟨entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_44, (submoduleMatrix_3 hl).impMono hl, ?_⟩
    rw [← hvImpl, ← (AlgebraicNumbersMatrixIntermediate.spanRangeIdentity_12 IsSymmSubCondition F.hw hom F.valuationIdentity_2).2, spanRangeIdentity_11 IsSymmSubCondition F.valuationIdentity_2 hom]
    exact distLeMul_32 F θ _ AlgebraicNumbersMatrixIntermediate.valuationIff_2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
