module
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

structure PairMemDomUpperData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends SubmoduleMaskElimMaskData L where
  algebraMapInProof : ℝ
  m0 : ℕ
  algebraMapInProof_5 : ModelCondition toSubmoduleMaskElimMaskData algebraMapInProof m0
  fueterPolyaConjectureStatement : IooCondition
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, PrimeDigitModel (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem (digits P)
  submoduleAddSubmonoid : Set Nat.Primes
  valuationCondition : ∀ P ∈ submoduleAddSubmonoid, ValuationCondition L P
  ι : ∀ P : Nat.Primes, P ∈ submoduleAddSubmonoid → 𝓞 L →+* AlgebraicClosureZMod P
  primesZMod : ∀ P : Nat.Primes, P ∈ submoduleAddSubmonoid → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  primesInProof_2 : ∀ (P : Nat.Primes) (hP : P ∈ submoduleAddSubmonoid) (n : ℕ) (a : 𝓞 L),
    (((primesZMod P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = primesZMod P hP n a
  hPrimesZModIdentity : ∀ (P : Nat.Primes) (hP : P ∈ submoduleAddSubmonoid) (a : 𝓞 L), ι P hP a = (((primesZMod P hP 1 a).val : ℕ) : AlgebraicClosureZMod P)


namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def derivationInProof : ZeroFreeHalfPlane.PairMemDomUpperData := ⟨w.A, w.deg, w.bGt, w.exact, w.fueterPolyaConjectureStatement, w.core, w.digits, w.sys⟩

open Classical in
def fractionRingAlgebraMap (P : Nat.Primes) (n : ℕ) : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.submoduleAddSubmonoid then (w.primesZMod P hP n).toAddMonoidHom else 0

open Classical in
def polynomialIdentity (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.submoduleAddSubmonoid then w.resInProof ⟨⟨P, w.ι P hP⟩, w.valuationCondition P hP⟩ y else 0

def pairNode (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) : valuationSubringInProof L := ⟨⟨P, w.ι P hP⟩, w.valuationCondition P hP⟩

abbrev submoduleInProof_5 (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : MixedSampleSpace → expIdentity w.D q) : MixedSampleSpace → 𝓞 L := fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)

abbrev submoduleSubfieldZMod (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : MixedSampleSpace → expIdentity w.D q) (t : MixedSampleSpace → 𝓞 L) : MixedSampleSpace → expIdentity w.D q :=
  fun o => expIdentity_3 (w.linearIndependentMemSubmodule β) (X o) (t o)



def subalgebraInProof (ω : TotalDegreeRegularCondition) : Prop := ↑ω.S ⊆ w.submoduleAddSubmonoid

def DigitsCondition (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (V : MixedSampleSpace → 𝓞 L) : Prop :=
  IsUniformLocal E ∧ eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (V o)) ≤ τ

def NameSpanChartKindData (ω : TotalDegreeRegularCondition) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : MixedSampleSpace → expIdentity w.D q) (x : w.W.M.F) (e τ ε : ℝ) : Prop :=
  ω.EvalGtNcardCondition ε fun P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.DigitsCondition P n τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) →
    dist (w.polynomialIdentity P x) (w.derivationInProof.coneImpl P n a E) ≤ e

structure NeZeroSubmoduleZModDigitsData (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (MixedSampleSpace → expIdentity w.D q) → w.W.M.F
  eqv : Eqv Y
  topInProof_2 : ∀ X, IsUniformLocal X → IsPolarToInvariants (Y X)
  fix : ∀ X, IsUniformLocal X → IsFixedByStabilizer X (Y X)
  approx : ∀ X, IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (Y X) R B e
  names : ∀ X, IsUniformLocal X → w.NameSpanChartKindData ω n a β X (Y X) e τ ε

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
