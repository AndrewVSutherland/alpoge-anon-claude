module
public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.ProfileSpans.LabSpanRange

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

def onePointZMod_18 (p : ℕ) (s : Option ℤ) : OnePoint (ZMod p) :=
  s.elim OnePoint.infty fun s => ((s : ZMod p) : OnePoint (ZMod p))

def submoduleZMod_31 {p n : ℕ} {I : Type} (E : I → MixedSampleSpace → ZMod (p ^ n)) (i j : I) (s : Option ℤ) : MixedSampleSpace → ZMod (p ^ n) :=
  s.elim (E j) fun s ω => E i ω + (s : ZMod (p ^ n)) * E j ω

def coneRange (p n : ℕ) [Fact p.Prime] {I : Type} (b : I → ℕ → ℝ → ℝ≥0) (i j : I) (A : Finset I) (t : ℝ≥0) : ℝ :=
  t * Cone.eNNRealLeMetric p n (b j) +
    ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun μ => b i m μ - b j m μ) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.eNNRealLeMetric p n (b α)

end ZeroFreeHalfPlane.Field
