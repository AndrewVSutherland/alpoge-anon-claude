module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)

def dNotMemAdjoin (ι : ℕ ↪ ℕ) (r : ℕ) : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p 0) ω

def mvPolynomialEqAeval (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (v : SpecAlgebraicClosureCarrier) : W.M.F :=
  coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v ⊞₂ ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
