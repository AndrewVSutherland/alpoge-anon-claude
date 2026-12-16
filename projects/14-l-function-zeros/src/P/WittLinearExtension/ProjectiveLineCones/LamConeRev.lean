module
public import P.WittLinearExtension.ProjectiveLineCones.LamLow
public import P.WittLinearExtension.ProjectiveLineCones.MatrixNonneg2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem lamConeRev (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) {u v : SpecAlgebraicClosureCarrier} (huv : SpecAlgebraicClosureCarrier.idealInclusion p u ≠ SpecAlgebraicClosureCarrier.idealInclusion p v) {a : FinSignTypeAttributeData r}
    (ha : MeasurableConditionCondition 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : SpecAlgebraicClosureCarrier) :
    L2Filtration.PairingsCancelOnSteps (mvPolynomialEqAeval S U lam ι r u) (mvPolynomialEqAeval S U lam ι r v) (coneRev S 1 a (dNotMemAdjoin ι r) w) := by
  have hopImpl := lamInProof_31 S (ι := ι) (r := r) hW hUo hUI hok huv
  rw [hopImpl.sEqStep]
  have h1 := RevBijectivePiFinTwoEquivTheory_2.matrixNonneg_30 S (ι := ι) hW hUo hUI hok ha haU w u
  have h2 := RevBijectivePiFinTwoEquivTheory_2.matrixNonneg_30 S (ι := ι) hW hUo hUI hok ha haU w v
  have h3 := hopImpl.matrixNonpos (coneRev S 1 a (dNotMemAdjoin ι r) w)
  linarith

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
