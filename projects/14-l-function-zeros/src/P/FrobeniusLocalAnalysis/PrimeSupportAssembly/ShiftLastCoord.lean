module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ValuationBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FlatBlock
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IicIdentity

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

namespace QuantitativeNeZeroStartScData

variable (subalgebraInProof)

def a₀ : ℝ := subalgebraInProof.h * subalgebraInProof.x

def repEqZero (b : Fin subalgebraInProof.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b

def mvPolynomialInProof_5 : ℕ := ⌈subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2⌉₊

def spanInsert_2 : ℝ := 2 * subalgebraInProof.x ^ 2 * subalgebraInProof.a₀

def bMembership (p : valuationSubringInProof L) : ℝ := subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ / (p.1.P : ℕ)

end QuantitativeNeZeroStartScData

def LocalResolutionData.SubringLocalResolutionDataCondition (E : LocalResolutionData L) (m : ℕ) (s : ℝ) (v : LocalResolutionData.PrimesResLargeErrData L) : Prop :=
  (∀ τ j d, v τ j d ≤ 1) ∧ (∀ τ j d, m ≤ d → v τ j d = 0) ∧ (∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) ∧
    MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe v) ∧
    ∃ f : LocalResolutionData.MvPolynomialSubringCondition L, (∀ τ j, f τ j ≤ m) ∧ (∀ τ k μ, E.coneAckMembershipNe v τ k μ ≤ E.idealInclusion f τ k μ) ∧
      ∀ V, E.univRange f V ≤ m / 2


namespace SubalgebraGamPrimitiveElementData

variable (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

def shiftLastCoord : ℝ := Real.log R.q₀

def evalIdentity_12 : ℕ := logInProof_54 R.valuationBound_2 R.shiftLastCoord

abbrev cardCharZero : Type := Fin subalgebraInProof.N ⊕ (Fin subalgebraInProof.I × Fin R.evalIdentity_12)

def subalgebraInProof_18 : R.cardCharZero → Fin subalgebraInProof.I
  | .inl ν => subalgebraInProof.detEqFromCols ν
  | .inr bi => bi.1

def S : R.cardCharZero → (L ≃ₐ[ℚ] L) → ℝ → ℝ
  | .inl ν => fun τ u => polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u
  | .inr bi => logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2

def subalgebraValuationBound (b : Fin subalgebraInProof.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := subalgebraInProof.repEqZero b + mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b)

def submoduleZMod_17 (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) : subalgebraInProof.w.W.M.F :=
  haveI := subalgebraInProof.neZeroInProof
  boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S k)) subalgebraInProof.q (X k)

def q' : ℕ := Q ^ R.r' * R.q₀ ^ subalgebraInProof.sc.n

def submoduleExpIdentity_16 (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') :
    R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q :=
  fun k => subalgebraInProof.w.submoduleSubfieldZMod 1 (X k) fun o => -subalgebraInProof.w.submoduleInProof_5 1 (Xb (R.subalgebraInProof_18 k)) o

def subalgebraInProof_13 (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') : subalgebraInProof.w.W.M.F :=
  entropyFiltration subalgebraInProof.w.W fun o => fun k => R.submoduleExpIdentity_16 X Xb k o

def cardSubalgebra : ℝ := Fintype.card R.cardCharZero * Fintype.card subalgebraInProof.w.D * Real.log subalgebraInProof.q

def NumberFieldLamCondition (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') : subalgebraInProof.w.W.M.F :=
  entropyFiltration subalgebraInProof.w.W fun o => ((fun b => expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (subalgebraInProof.w.submoduleInProof_5 1 (Xb b) o)), fun k => R.submoduleExpIdentity_16 X Xb k o)

end SubalgebraGamPrimitiveElementData

namespace SubalgebraGamPrimitiveElementData

variable (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

instance instNeZero_17 : NeZero R.q' := ⟨by
  unfold q'; exact mul_ne_zero (pow_ne_zero _ R.primeInProof_3.ne_zero) (pow_ne_zero _ R.primeInProof_2.ne_zero)⟩


def natDegreeLtOfLeOfLt : Finset (valuationSubringInProof L) := R.supp.filter fun p => K₀ < (p.1.P : ℕ)

def valuationSubringInProof_42 : Finset (valuationSubringInProof L) := R.supp.filter fun p => (p.1.P : ℕ) = Q



def submoduleEqv (p : valuationSubringInProof L) (hp : p ∈ R.supp) (v : Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L) (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q)
    (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') : subalgebraInProof.w.W.M.F :=
  boxSum Finset.univ (fun b => (R.detLog p hp).A • R.ℛ.fractionRingAlgebraMap ((R.detLog p hp).coneAckMembershipNe (v b)) R.q' (Xb b)) ⊞₂
    (subalgebraInProof.bMembership p).toNNReal • R.subalgebraInProof_13 X Xb

def subalgebraInProof_21 (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') : subalgebraInProof.w.W.M.F :=
  subalgebraInProof.spanInsert_2.toNNReal • R.NumberFieldLamCondition X Xb

def localResolutionData_3 (p : valuationSubringInProof L) (hp : p ∈ R.supp) (b : Fin subalgebraInProof.I) : LocalResolutionData.MvPolynomialSubringCondition L := fun τ j =>
  ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b), (R.detLog p hp).flat subalgebraInProof.a₀ (R.S k) τ j

def HaveISubalgebraCondition (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') : Prop :=
  haveI := subalgebraInProof.neZeroInProof
  IsUniformLocal fun o => ((fun k => X k o), fun b => Xb b o)

end SubalgebraGamPrimitiveElementData

namespace SubalgebraGamPrimitiveElementData

variable (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

def logLeFinrank : Finset R.supp := R.supp.attach.filter fun p => K₀ < (p.1.1.P : ℕ)

def suppInProof_2 : Finset R.supp := R.supp.attach.filter fun p => (p.1.1.P : ℕ) = Q

abbrev L' (p : R.supp) : LocalResolutionData L := R.detLog p.1 p.2

end SubalgebraGamPrimitiveElementData

end ArtinLSeries
