module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

def zMod_9 (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -c; 0, 1]

structure NodeInjInjectiveNodeData (A : ArithmeticGaussianGeometry) (k : ℕ) where
  E : SupportMonomialDataMatrixDegData A k
  node : Fin k → ℤ
  inj : Function.Injective node
  hZModIdentity_3 : ∀ v, E.existsIsUnitFactorial v = zMod_9 (node v)
  intermediateFieldFrame : ℕ
  hOneBound_6 : 1 ≤ intermediateFieldFrame
  arrIdentityIdentity : ∀ v, E.R v = intermediateFieldFrame
  two_le : 2 ≤ k

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def mvPolynomialEqAeval (a : ℕ) (w : Fin k) : ℤ × ℤ := ((a : ℤ) * F.node w + 1, a)

def u (a : ℕ) (w v : Fin k) : ℤ := (a : ℤ) * (F.node w - F.node v) + 1

def univErase (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (F.node w))

def polynomialNode_3 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (F.node w))

def metricStrictBound (v : Fin k) : ℤ := (F.univErase v).eval (F.node v)

def submoduleRatFunc (v : Fin k) : ℝ := Real.log |(F.metricStrictBound v : ℝ)|

def padicValIntLog_3 (v : Fin k) (ℓ : Nat.Primes) : ℝ := padicValInt ℓ (F.metricStrictBound v) * Real.log ℓ

def S : A.M.Sub (Fin (2 * F.intermediateFieldFrame) × Fin k) := SubmoduleSystem.Sub.pi fun v => mulEqPrime (F.E.z v) F.intermediateFieldFrame

def matrixInProof_40 : Matrix (Fin (k * (2 * F.intermediateFieldFrame))) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℤ :=
  Matrix.of fun n fIff => ((Polynomial.X - Polynomial.C (F.node fIff.2)) ^ (fIff.1 : ℕ) * F.univErase fIff.2 ^ (2 * F.intermediateFieldFrame)).coeff n

def endInProof : ℝ :=
  (1 - 1 / (k : ℝ)) * ∑ v, conePairing (F.E.z v) (F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)) -
    (1 - 1 / (2 * k : ℝ)) * F.E.saturatedFiltration.limUnderCofinite F.E.saturatedFiltration + 1 / 2 * ∑ v, radius (F.E.z v) ^ 2

def logDetEqMax (v : Fin k) : A.M.F := (F.E.z v).shift F.intermediateFieldFrame

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
