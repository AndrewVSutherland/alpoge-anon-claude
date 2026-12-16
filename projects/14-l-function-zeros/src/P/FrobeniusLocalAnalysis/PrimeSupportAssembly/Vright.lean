module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

namespace IsGaloisScTheory

variable (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

def subalgebraInProof_102 (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) : subalgebraInProof.w.W.M.F :=
  haveI := subalgebraInProof.neZeroInProof
  boxSum Finset.univ fun ν : Fin subalgebraInProof.N => R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S (.inl ν))) subalgebraInProof.q (X (.inl ν))

def subalgebraInProof_116 (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) : subalgebraInProof.w.W.M.F :=
  haveI := subalgebraInProof.neZeroInProof
  boxSum Finset.univ fun bi : Fin subalgebraInProof.I × Fin R.evalIdentity_12 => R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S (.inr bi))) subalgebraInProof.q (X (.inr bi))

def ExpIdentityCarrier_2 (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') :
    MixedSampleSpace → (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q) :=
  fun o k => R.submoduleExpIdentity_16 X Xb k o

def Vright (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') :
    MixedSampleSpace → (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D (Q ^ R.r')) × (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q) :=
  fun o => ((fun b => expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (subalgebraInProof.w.submoduleInProof_5 1 (Xb b) o)), fun k => R.submoduleExpIdentity_16 X Xb k o)

def weierstrassCurve_3 : ℝ := (subalgebraInProof.x * (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp))⁻¹

def inrGt : ℝ := min (weierstrassCurve_3 R) (subalgebraInProof.x ^ (-14 : ℝ))

end IsGaloisScTheory


end ArtinLSeries
