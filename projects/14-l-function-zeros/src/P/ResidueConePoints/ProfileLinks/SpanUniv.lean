module
public import P.ResidueConePoints.ProfileLinks.ConeToNNReal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.RevMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

def submoduleZMod_78 {r n : ℕ} (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (j : ℕ) : MixedSampleSpace → Fin (r + 1) → ZMod p :=
  fun ω α => digitAt p j (Z ω α)

def artinLSeries_45 (r : ℕ) (ω c : ℝ → ℝ≥0) (i : Fin (r + 1)) : ℝ → ℝ≥0 := (r - (i : ℕ)) • ω + c

def spanUniv_26 (D : PrimeDigitModel W) {r : ℕ} (γ : Fin (r + 1) → ℝ → ℝ≥0) (e : MixedSampleSpace → Fin (r + 1) → ZMod p) : SpecAlgebraicClosureCarrier → W.M.F
  | none => boxSum Finset.univ fun i => D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (γ (Fin.rev i))) fun ω => e ω i
  | some u => boxSum Finset.univ fun i => D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (γ i)) fun ω => aevalIdentity_6 (u : ZMod p) (e ω) i

end ArtinLSeries.ProjectiveLineCones.RevMeasureTheoryTheory
