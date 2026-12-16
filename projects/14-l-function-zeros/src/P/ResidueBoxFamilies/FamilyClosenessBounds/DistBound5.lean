module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MatrixLePow
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem minEqMul_2 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    rangeIoi n (fun m μ => min (a m μ) θ) (fun m μ => a m μ - θ) =
      θ * rangeIoi_2 n (fun m μ => a m μ - θ) := by
  unfold rangeIoi rangeIoi_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext μ
  dsimp only
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h]
    simp
  · rw [min_eq_right h]
    ring

private theorem minEqA_2 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
  funext m μ
  simp only [Pi.add_apply]
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h, min_eq_left h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem matrixArtinLSeries {Q : ℕ} [NeZero Q] {a b c : ℕ → ℝ → ℝ≥0} (habc : a + b = c)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc)
    (lab_2 : w.AtTopMeasureCondition sc Q a) (Jb : w.AtTopMeasureCondition sc Q b) (MatrixSuccCondition : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • c))
    {hZeroGe_5 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • c)} (hXInProof : NeZeroSubmoduleZModData hZeroGe_5) {ζ : NeZeroFamZModCellData w sc q a} {ζ' : NeZeroFamZModCellData w sc q b}
    (hζ : NeZeroSubmoduleZModData ζ) (hζ' : NeZeroSubmoduleZModData ζ') {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    |conePairing (ζ.Y X) (ζ'.Y X) - rangeIoi sc.n a b| ≤ oneInProof sc 2 ^ 2 / 100 := by
  subst habc
  exact ArtinLSeries.ResidueFamilyEstimates.matrixLePow_5 hQ hLogLePow_11 hT lab_2 Jb MatrixSuccCondition hXInProof hζ hζ' hX

private theorem sqrtBound_6 (hT : TendstoNhdsCondition sc) :
    6 * (1 / sc.T) + oneInProof sc 2 ^ 2 / 50 ≤ sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 := by
  have coefficientNormInProof_3 : (10 : ℝ) ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  norm_num at coefficientNormInProof_3
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) coefficientNormInProof_3
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  set x := sc.T ^ (1 / 9 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hT0Impl _
  have hPowLeX : x ^ 9 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hE : oneInProof sc 2 = x⁻¹ := by
    unfold oneInProof
    rw [hx, ← Real.rpow_neg hT0Impl.le]
    norm_num
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    have h9Impl := pow_lt_pow_left₀ h hx0.le (by norm_num : (9 : ℕ) ≠ 0)
    rw [hPowLeX] at h9Impl
    norm_num at h9Impl
    linarith
  have h8Impl : (256 : ℝ) ≤ x ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hx2 8
    norm_num at this
    linarith
  have hkeyImpl : 100 * x ≤ x ^ 9 := by
    have : x ^ 9 = x * x ^ 8 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h8Impl hx0.le]
  have hEvalGtInl : 1 / sc.T ≤ x⁻¹ / 100 := by
    rw [← hPowLeX, div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, one_mul,
      le_div_iff₀ hx0]
    linarith
  have hE1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hE0 : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
  have hsq : x⁻¹ ^ 2 ≤ x⁻¹ := by nlinarith
  have hmarkedImpl : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  rw [hE]
  nlinarith

theorem distBound_171 (hθ : sc.T⁻¹ ≤ θ) (hOneLeExp : θ ≤ 1) (hT : TendstoNhdsCondition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (hXInProof_5 : w.AtTopMeasureCondition sc Q a) (hMinGt_4 : w.AtTopMeasureCondition sc Q (fun m μ => min (a m μ) θ)) (hSubGt_4 : w.AtTopMeasureCondition sc Q (fun m μ => a m μ - θ))
    (hZeroGe_15 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • a)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (hMinGt_11 : w.AtTopMeasureCondition sc Q₂ (fun m μ => min (a m μ) θ))
    {hMinGt : NeZeroFamZModCellData w sc q (fun m μ => min (a m μ) θ)} {minInProof_14 : NeZeroFamZModCellData w sc q (fun m μ => a m μ - θ)} {minInProof_12 : NeZeroFamZModCellData w sc q' (fun m μ => a m μ - θ)}
    {minInProof_17 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • a)} (hPowEqOne : NeZeroSubmoduleZModData hMinGt) (minInProof_15 : NeZeroSubmoduleZModData minInProof_14) (minInProof_13 : NeZeroSubmoduleZModData minInProof_12)
    (minInProof_16 : NeZeroSubmoduleZModData minInProof_17) {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (hMinGt.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') (minInProof_14.Y (fun o => Z o + ((X' o).val : ZMod q))) ^ 2 ≤
      dist (hMinGt.Y Z ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') (minInProof_12.Y X') ^ 2 + sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 := by
  set W := w.A.toGaussianGeometry with hW
  set D : MixedSampleSpace → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hZImpl : IsUniformLocal Z := ExportDependsOnTheory.submoduleSubmoduleHA setoidInProof_19
  have hX' : IsUniformLocal X' := ExportDependsOnTheory.submoduleHASubmodule setoidInProof_19
  have hIndepEqIndepIff_5 : Indep Z X' := ((indepIff).1 setoidInProof_19).2.2
  have hsh := Indep.mvPolynomialDvdAeval hZImpl hIndepEqIndepIff_5 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)
  have hDU : IsUniformLocal D := hsh.1
  have hDX : Indep D X' := hsh.2
  have submoduleZMod_2 : IsFixedByStabilizer X' (θ • entropyFiltration W X') := ShareDistSmulTheory.submoduleMatrix_7 (submoduleMatrix_3 hX'.1) θ
  have hSubmoduleMatrixEqFix_13 : IsFixedByStabilizer D (hMinGt.Y D) := hMinGt.fix D hDU
  have hSubmoduleMatrixEqFix_8 : IsFixedByStabilizer D (minInProof_14.Y D) := minInProof_14.fix D hDU
  have hSubmoduleMatrixEqFix_10 : IsFixedByStabilizer Z (hMinGt.Y Z) := hMinGt.fix Z hZImpl
  have hSubmoduleMatrixEqFix_6 : IsFixedByStabilizer X' (minInProof_12.Y X') := minInProof_12.fix X' hX'
  have nN : ∀ y : w.A.M.F, y.firstMoment = 0 → IsPolarToInvariants y := fun y h => matrixCondition_2 h
  have hMeanIdentity_7 := hMinGt.mean D hDU
  have hMeanIdentity_6 := minInProof_14.mean D hDU
  have hMeanIdentity_9 := hMinGt.mean Z hZImpl
  have hHX_10 := nN _ hMeanIdentity_7
  have inrGt_8 := nN _ hMeanIdentity_6
  have hHX_9 := nN _ hMeanIdentity_9
  have i0 : IsPolarToInvariants (0 : w.A.M.F) := nN _ (by rw [L2Filtration.valueEqZero_6])
  have hMatrixConditionEqAddIdentity : IsPolarToInvariants (hMinGt.Y D ⊞₂ minInProof_14.Y D) := nN _ (by rw [L2Filtration.addIdentity, hMeanIdentity_7, hMeanIdentity_6]; ring)
  have hMatrixConditionIdentity_38 : IsPolarToInvariants (hMinGt.Y D ⊞₂ 0) := by rw [boxEqTop]; exact hHX_10
  have hMatrixConditionIdentity_30 : IsPolarToInvariants (hMinGt.Y Z ⊞₂ 0) := by rw [boxEqTop]; exact hHX_9
  have submoduleMatrix := (distIdentity_2 (W := W) hDX hHX_10 inrGt_8 hMatrixConditionEqAddIdentity hSubmoduleMatrixEqFix_13 hSubmoduleMatrixEqFix_8 submoduleZMod_2 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 X')).2.1
  have N2 := (distIdentity_2 (W := W) hDX hHX_10 i0 hMatrixConditionIdentity_38 hSubmoduleMatrixEqFix_13 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 D) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 X') submoduleZMod_2).2.1
  have onePoint_2 := (distIdentity_2 (W := W) hIndepEqIndepIff_5 hHX_9 i0 hMatrixConditionIdentity_30 hSubmoduleMatrixEqFix_10 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z) submoduleZMod_2 hSubmoduleMatrixEqFix_6).2.1
  have AlgebraicNumbersIsCMCondition_2 := (distIdentity_2 (W := W) hIndepEqIndepIff_5 hHX_9 i0 hMatrixConditionIdentity_30 hSubmoduleMatrixEqFix_10 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 X') submoduleZMod_2).2.1
  simp only [boxEqTop, xIdentity, matrixEqZero_2, matrixEqZero, add_zero, zero_add] at submoduleMatrix N2 onePoint_2 AlgebraicNumbersIsCMCondition_2
  have mulIdentity_288 := hPowEqOne.powEqFinrank D hDU
  have hHX_7 := hPowEqOne.powEqFinrank Z hZImpl
  have hHX_11 := minInProof_15.powEqFinrank D hDU
  have hHXIdentity_3 := minInProof_13.powEqFinrank X' hX'
  have hpa := minInProof_13.submoduleZMod_73 X' hX'
  have hMLeR_2 := matrixArtinLSeries (minEqA_2 a θ) hQ hLogLePow_11 hT hMinGt_4 hSubGt_4 hZeroGe_15 minInProof_16 hPowEqOne minInProof_15 hDU
  have hg := minEqMul_2 sc.n a θ
  have hpF : conePairing (θ • entropyFiltration W X') (minInProof_12.Y X') = θ * conePairing (minInProof_12.Y X') (entropyFiltration W X') := by
    rw [matrixIdentity_4, matrixIdentity (entropyFiltration W X')]
  have du := integrableOnEqIoi (hMinGt.Y D ⊞₂ θ • entropyFiltration W X') (minInProof_14.Y D)
  have algebraMapInProof_173 := integrableOnEqIoi (hMinGt.Y Z ⊞₂ θ • entropyFiltration W X') (minInProof_12.Y X')
  have nu := powEqMatrix (hMinGt.Y D) (θ • entropyFiltration W X')
  have maxBound_2 := powEqMatrix (hMinGt.Y Z) (θ • entropyFiltration W X')
  have hs := sqrtBound_6 hT
  have hNNRealIdentity_6 : (θ : ℝ) ≤ 1 := by exact_mod_cast hOneLeExp
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  rw [abs_le] at mulIdentity_288 hHX_7 hHX_11 hHXIdentity_3 hpa hMLeR_2
  have coefficientNormInProof : (0 : ℝ) ≤ 1 / sc.T := by
    have : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
    positivity
  have expInProof_156 : (θ : ℝ) * (1 / sc.T) ≤ 1 / sc.T := mul_le_of_le_one_left coefficientNormInProof hNNRealIdentity_6
  have hMatrixBound_23 : (θ : ℝ) * conePairing (minInProof_12.Y X') (entropyFiltration W X') ≤
      θ * rangeIoi_2 sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpa.2]) hValuePos_26
  rw [du, algebraMapInProof_173, nu, maxBound_2, submoduleMatrix, onePoint_2, N2, AlgebraicNumbersIsCMCondition_2, hpF]
  rw [hg] at hMLeR_2
  linarith only [mulIdentity_288.1, mulIdentity_288.2, hHX_7.1, hHX_7.2, hHX_11.1, hHX_11.2, hHXIdentity_3.1, hHXIdentity_3.2, hMLeR_2.1, hMLeR_2.2, hMatrixBound_23, expInProof_156, hs, coefficientNormInProof]

end ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory
