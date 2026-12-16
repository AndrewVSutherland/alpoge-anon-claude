module
public import P.ResidueConePoints.ProfileSpans.AddEqMin
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.Framework.PointHyperplaneModels.SL2Representations.ExistsMatrixTrace
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime]

def subfieldInvFun {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : MonotoneCharZeroCondition p M :=
  submoduleInProof_34 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)

def toNNRealMin (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

def toNNRealInProof_5 (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * onePointZMod_7 N fun v => d v m μ / μ.toNNReal

def coneInProof_8 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => ZeroFreeHalfPlane.aevalEqRange p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + toNNRealMin N (a - c) m μ) / 2

def coneInProof_7 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => ZeroFreeHalfPlane.aevalEqRange p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - toNNRealMin N (a - c) m μ) / 2

def rangeToNNReal (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in windowRange p, ((toNNRealInProof_5 N (a - c) m μ : ℝ) ^ 2 - (toNNRealMin N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p

def gam_5 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then gam U else if i = m then (1 - ε) • gam U else 0

def gam_4 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then gam U else if i = m then ε • gam U else 0

variable {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

def cardGam (S : PrimePowerFiltrationSystem D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) : MonotoneCharZeroCondition p W.M :=
  (N.card : ℝ≥0)⁻¹ • subfieldInvFun N fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v

end ZeroFreeHalfPlane.Cone
