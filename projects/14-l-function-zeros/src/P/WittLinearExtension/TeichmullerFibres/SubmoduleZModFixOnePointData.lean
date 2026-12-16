module
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

def SpecAlgebraicClosureCarrier.mvPolynomialEqAeval (p : ℕ) [Fact p.Prime] (v : SpecAlgebraicClosureCarrier) : OnePoint (PrimeFieldClosure p) := onePointEmbedding (K := PrimeFieldClosure p) p (SpecAlgebraicClosureCarrier.idealInclusion p v)

structure SubmoduleZModFixOnePointData (n : ℕ) (U : Set ℝ) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (v₀ : ℤ)
    (c : Fin (r + 1) → ℕ → ℝ≥0) (η : MonotoneCharZeroCondition p W.M) : Prop where
  transNeENNReal : η.MatrixSubmonoidEndCondition
  fix : ∀ s, IsFixedByStabilizer Z (η.ringHomBound s)
  pos : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η
  neg : ∀ B : FamElimInrDepNilData, -coneInProof_9 p n (gam_2 c U) ≤ conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) η
  powEqFinrank : radius η ^ 2 = coneInProof_3 p n (gam_2 c U) (gam_2 c U)
  con : ∀ y, AntitoneCondition n y → CastSuccSuccCondition_2 p (gam U) (gam_2 y U) →
    coneInProof_3 p n (gam_2 y U) (gam_2 c U) ≤ submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v₀)) (coneAevalIdentity S n (gam_2 y U) Z v₀) η
  fib : CastSuccSuccCondition_2 p (gam U) (gam_2 c U) → η.ringHomBound (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v₀)) = coneAevalIdentity S n (gam_2 c U) Z v₀
  dg : UnivFilterCondition_2 p (gam_2 c U) → η.ringHomEqSupport ≤ matrixZModRange p n (gam_2 c U)
  hXBound_2 : UnivFilterCondition_2 p (gam_2 c U) → ∀ x : ℝ≥0, x ≤ 1 →
    x * coneInProof_3 p n (coneInProof_6 r n (gam U)) (gam_2 c U) ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (x • coneRev_2 S n (coneInProof_6 r n (gam U)) Z) η
  hSubmonoidEndEqMatrix : UnivFilterCondition_2 p (gam_2 c U) → ∀ y, AntitoneCondition n y → UnivFilterCondition_2 p (gam_2 y U) → CastSuccSuccCondition_2 p (gam U) (gam_2 y U) →
    coneInProof_3 p n (gam_2 y U) (gam_2 c U) ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (coneRev_2 S n (gam_2 y U) Z) η
  gen : UnivFilterCondition_2 p (gam_2 c U) → ∀ y, AntitoneCondition n y → UnivFilterCondition_2 p (gam_2 y U) → ∀ v : SpecAlgebraicClosureCarrier,
    conePairing (submonoidEnd.coeffEqSupport _ (coneRev S n (gam_2 y U) Z v)) η = coneRev_3 p n (gam_2 y U) (gam_2 c U)
  hConeRevIdentity : CastSuccSuccCondition p (gam_2 c U) → ∀ v : SpecAlgebraicClosureCarrier, η.ringHomBound (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v) = coneRev S n (gam_2 c U) Z v
  gamAntitoneCondition : CastSuccSuccCondition p (gam_2 c U) → ∀ (v : ℤ) y, AntitoneCondition n y → CastSuccSuccCondition_2 p (gam U) (gam_2 y U) →
    coneInProof_3 p n (gam_2 y U) (gam_2 c U) ≤ submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (coneAevalIdentity S n (gam_2 y U) Z v) η

end ArtinLSeries.ProjectiveLineCones
