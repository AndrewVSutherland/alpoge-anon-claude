module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.UnfoldArtinLSeries
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem artinLSeriesHu {s t u : ℕ → ℝ → ℝ≥0} (hu : s + t = u) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc) (Js : w.AtTopMeasureCondition sc Q s) (mvPolynomialWittVector_2 : w.AtTopMeasureCondition sc Q t)
    (matrixInProof_971 : w.AtTopMeasureCondition sc Q u) (J0Impl : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • u)) (LamAlgebraicNumbersCondition : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (u + s)))
    (NumberFieldIsCMCondition : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (u + t)))
    {hXInProof_4 : NeZeroFamZModCellData w sc q s} {hXInProof_17 : NeZeroFamZModCellData w sc q t} {hXInProof_23 : NeZeroFamZModCellData w sc q u}
    {naturalInProof_46 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • u)} {hZeroGe_4 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (u + s))}
    {hZeroGe_11 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (u + t))} (hs : NeZeroSubmoduleZModData hXInProof_4) (ht : NeZeroSubmoduleZModData hXInProof_17) (hu' : NeZeroSubmoduleZModData hXInProof_23)
    (h0 : NeZeroSubmoduleZModData naturalInProof_46) (h1 : NeZeroSubmoduleZModData hZeroGe_4) (h2 : NeZeroSubmoduleZModData hZeroGe_11) :
    CondSuccCondition (add hXInProof_4.toFamImpl hXInProof_17.toFamImpl) hXInProof_23.toFamImpl (oneInProof sc 2) := by
  subst hu
  exact ArtinLSeries.ResidueFamilyEstimates.unfoldArtinLSeries hQ hLogLePow_11 hT Js mvPolynomialWittVector_2 matrixInProof_971 J0Impl h0 LamAlgebraicNumbersCondition h1 NumberFieldIsCMCondition h2 hs ht hu'

theorem distLeMul_46 (hT : TendstoNhdsCondition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (hXInProof_5 : w.AtTopMeasureCondition sc Q a) (hMinGt_4 : w.AtTopMeasureCondition sc Q (fun m μ => min (a m μ) θ)) (hSubGt_4 : w.AtTopMeasureCondition sc Q (fun m μ => a m μ - θ))
    (hZeroGe_15 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • a)) (hZeroGe_23 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (hZeroGe_22 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    {ζ : NeZeroFamZModCellData w sc q a} {hMinGt : NeZeroFamZModCellData w sc q (fun m μ => min (a m μ) θ)} {minInProof_14 : NeZeroFamZModCellData w sc q (fun m μ => a m μ - θ)}
    {minInProof_17 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • a)} {minInProof_18 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {minInProof_20 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))} (hζ : NeZeroSubmoduleZModData ζ) (hPowEqOne : NeZeroSubmoduleZModData hMinGt) (minInProof_15 : NeZeroSubmoduleZModData minInProof_14)
    (minInProof_16 : NeZeroSubmoduleZModData minInProof_17) (minInProof_19 : NeZeroSubmoduleZModData minInProof_18) (minInProof_21 : NeZeroSubmoduleZModData minInProof_20)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X')
      (hMinGt.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂ minInProof_14.Y (fun o => Z o + ((X' o).val : ZMod q))) ≤ 2 * oneInProof sc 2 := by
  classical
  set W := w.A.toGaussianGeometry with hW
  have hZImpl : IsUniformLocal Z := ExportDependsOnTheory.submoduleSubmoduleHA setoidInProof_19
  have hX' : IsUniformLocal X' := ExportDependsOnTheory.submoduleHASubmodule setoidInProof_19
  have hIndepEqIndepIff_5 : Indep Z X' := ((indepIff).1 setoidInProof_19).2.2
  obtain ⟨hDU, hDX⟩ := Indep.mvPolynomialDvdAeval hZImpl hIndepEqIndepIff_5 (fun x : ZMod q' => Equiv.addRight (((x.val : ℕ)) : ZMod q))
  simp only [Equiv.coe_addRight] at hDU hDX
  set D : MixedSampleSpace → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hsum : (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
    funext m μ
    simp only [Pi.add_apply]
    rw [add_comm]
    exact tsub_add_min
  have hN := artinLSeriesHu hsum hQ hLogLePow_11 hT hMinGt_4 hSubGt_4 hXInProof_5 hZeroGe_15 hZeroGe_23 hZeroGe_22 hPowEqOne minInProof_15 hζ minInProof_16 minInProof_19 minInProof_21 D hDU
  change dist (hMinGt.Y D ⊞₂ minInProof_14.Y D) (ζ.Y D) ≤ oneInProof sc 2 at hN
  have mF : (θ • entropyFiltration W X').firstMoment = 0 := ArtinLSeries.FamImpl.valueEqZero_61 θ X' hX'
  have fractionRingMvPolynomial_13 : IsPolarToInvariants (θ • entropyFiltration W X') := matrixCondition_2 mF
  have submoduleZMod_2 : IsFixedByStabilizer X' (θ • entropyFiltration W X') := ShareDistSmulTheory.submoduleMatrix_7 (submoduleMatrix_3 hX'.1) θ
  have isHomogeneousIdentity : IsFixedByStabilizer D (hMinGt.Y D) := hMinGt.fix D hDU
  have fr : IsFixedByStabilizer D (minInProof_14.Y D) := minInProof_14.fix D hDU
  have hreg := (distIdentity_3 (W := W) hDX.symm fractionRingMvPolynomial_13 submoduleZMod_2 isHomogeneousIdentity fr).2
  have e1 : hMinGt.Y D ⊞₂ θ • entropyFiltration W X' ⊞₂ minInProof_14.Y D = (hMinGt.Y D ⊞₂ minInProof_14.Y D) ⊞₂ θ • entropyFiltration W X' := by
    rw [boxMidIdentityEq (hMinGt.Y D ⊞₂ minInProof_14.Y D), hreg, boxMidIdentityEq (θ • entropyFiltration W X') (hMinGt.Y D)]
  rw [e1]
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : 0 ≤ oneInProof sc 2 := Real.rpow_nonneg hT0Impl _
  calc _ ≤ dist (ζ.Y D) (hMinGt.Y D ⊞₂ minInProof_14.Y D) := ShareDistSmulTheory.distBound_17 _ _ _
    _ ≤ oneInProof sc 2 := by rw [dist_comm]; exact hN
    _ ≤ 2 * oneInProof sc 2 := by linarith

end ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory
