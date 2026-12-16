module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.RationalPointInProof

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable (A : ArithmeticGaussianGeometry) {Γ Δ Θ : Type}

theorem matrixLeSqrt {U : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hU : Loc U) (hV : Loc V) (hZImpl : Loc Z)
    (hUV : Indep U V) (indepInProof_54 : Indep (pairVariables Z U) V) {a x : A.M.F} (ha : a.firstMoment = 0) (hxm : x.firstMoment = 0) (hx : IsFixedByStabilizer Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (heImpl : 0 ≤ e') (hHUImpl : H U ≤ T) (hHV : H V ≤ T)
    (hd : dist (a ⊞₂ entropyFiltration A.toGaussianGeometry V) (x ⊞₂ entropyFiltration A.toGaussianGeometry V) ≤ e) (pairInProof_27 : conePairing a (entropyFiltration A.toGaussianGeometry (pairVariables U V)) ≤ e')
    (hlowImpl : 0 ≤ conePairing a (entropyFiltration A.toGaussianGeometry U) + e') :
    conePairing x (entropyFiltration A.toGaussianGeometry U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  exact ArtinLSeries.MatrixDimDimData.matrixLeSqrt A.toGaussianGeometry hU hV hZImpl hUV indepInProof_54 ha (matrixCondition_2 hxm) hx hΛ heImpl hHUImpl hHV hd pairInProof_27 hlowImpl

theorem matrixSqrt {c : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hc : Loc c) (hZImpl : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.firstMoment = 0) (hx' : x'.firstMoment = 0) (hfix : IsFixedByStabilizer Z x') {e e' T : ℝ}
    (hHc : H c ≤ T) (hna : radius a ≤ 2 * Real.sqrt T) (hnx : radius x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ entropyFiltration A.toGaussianGeometry c) (x' ⊞₂ entropyFiltration A.toGaussianGeometry c) ≤ e) (hn : |radius a ^ 2 - radius x' ^ 2| ≤ e') :
    |conePairing a (entropyFiltration A.toGaussianGeometry c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  exact ArtinLSeries.MatrixDimDimData.matrixSqrt A.toGaussianGeometry hc hZImpl hZc ha hx' (matrixCondition_2 hx') hfix hHc hna hnx hd hn

theorem distLeSqrt_4 {c : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hc : Loc c) (hZImpl : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.firstMoment = 0) (hx' : x'.firstMoment = 0) (hfix : IsFixedByStabilizer Z x') {e e' T : ℝ}
    (hHc : H c ≤ T) (hna : radius a ≤ 2 * Real.sqrt T) (hnx : radius x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ entropyFiltration A.toGaussianGeometry c) (x' ⊞₂ entropyFiltration A.toGaussianGeometry c) ≤ e) (hn : |radius a ^ 2 - radius x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • entropyFiltration A.toGaussianGeometry c) (x' ⊞₂ ρ • entropyFiltration A.toGaussianGeometry c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  exact ArtinLSeries.MatrixDimDimData.distLeSqrt_4 A.toGaussianGeometry hc hZImpl hZc ha hx' (matrixCondition_2 hx') hfix hHc hna hnx hd hn hρ

theorem distIdentity_73 {X : MixedSampleSpace → Γ} {c : MixedSampleSpace → Δ} (hX : Loc X) (hc : Loc c) (hXc : Indep X c)
    {x x' : A.M.F} (hxm : x.firstMoment = 0) (hValueEqZero_52 : x'.firstMoment = 0) (hx : IsFixedByStabilizer X x) (hx' : IsFixedByStabilizer X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • entropyFiltration A.toGaussianGeometry c) (x' ⊞₂ ρ • entropyFiltration A.toGaussianGeometry c) = dist x x' := by
  exact ArtinLSeries.MatrixDimDimData.distIdentity_73 A.toGaussianGeometry hX hc hXc (matrixCondition_2 hxm) (matrixCondition_2 hValueEqZero_52)
    (matrixCondition_2 (by rw [L2Filtration.addIdentity, hxm, hValueEqZero_52, add_zero])) hx hx' ρ

theorem xIdentity_27 {X : MixedSampleSpace → Γ} {c : MixedSampleSpace → Δ} (hX : Loc X) (hc : Loc c) (hXc : Indep X c)
    {x : A.M.F} (hxm : x.firstMoment = 0) (hx : IsFixedByStabilizer X x) (ρ : ℝ≥0) :
    projFixedByStabilizer X (x ⊞₂ ρ • entropyFiltration A.toGaussianGeometry c) = x := by
  exact ArtinLSeries.MatrixDimDimData.xIdentity_27 A.toGaussianGeometry hX hc hXc (matrixCondition_2 hxm) hx ρ

end ArtinLSeries.MatrixDimDimData.RationalPointInProof
