module
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.AdjoinMembershipNeZeroScData
public import P.GaloisReductionEstimates.RationalPointHeights.SuppIntegralIdentity2
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ValuationSubring
public import P.GaloisPrimeEstimates.ModulusChanges.ModModOfDvd
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace AdjoinMembershipNeZeroScData
variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership)

def N₀ : ℕ := ∏ Q ∈ D.Qs, (Q : ℕ)

def M (α : κ) : ℕ := D.N₀ * D.u α

def Ω (α : κ) : ℕ := w.m0 * D.M α

def P₂ : Finset (valuationSubringInProof L) := valuationSubringInProof_25 D.Qs

open Classical in
def toNNRealInProof (α : κ) (p : valuationSubringInProof L) : ℝ := if p ∈ D.Ps then D.s α p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def valuationSubringInProof_19 (p : valuationSubringInProof L) : ℝ := if p ∈ D.Ps then D.valuationSubringInProof_6 p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def idealInProof_5 (p : valuationSubringInProof L) : Ideal (𝓞 L) :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)}
  else Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

abbrev TopGoodCutEqnData (α : κ) : Type := (w.D → ZMod (D.v₁ * D.v' α)) × expIdentity w.D w.m0

def submoduleInProof_144 (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) (i : κ × Fin D.N) : MixedSampleSpace → 𝓞 L :=
  w.submoduleInProof_5 1 fun o => expIdentity_13 w.m0 (D.M i.1) (X i o)

def toNNRealInProof_11 (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) (i : κ × Fin D.N) (o : MixedSampleSpace) : D.TopGoodCutEqnData i.1 :=
  zModExpIdentity w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o)

def submoduleInProof_162 (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) (p : valuationSubringInProof L) (i : κ × Fin D.N) (o : MixedSampleSpace) :
    AlgebraicClosureZMod p.1.P × D.TopGoodCutEqnData i.1 :=
  (p.1.ι (D.submoduleInProof_144 X i o), D.toNNRealInProof_11 X i o)

def expIdentity_18 (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) (i : κ × Fin D.N) (o : MixedSampleSpace) : expIdentity w.D D.N₀ × D.TopGoodCutEqnData i.1 :=
  (expIdentity_2 (w.linearIndependentMemSubmodule 1) D.N₀ (D.submoduleInProof_144 X i o), D.toNNRealInProof_11 X i o)

def IsAlgebraicCoeffCondition (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) : w.W.M.F := entropyFiltration w.W fun o i => D.expIdentity_18 X i o

open Classical in
def submoduleToNNReal (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) (p : valuationSubringInProof L) : w.W.M.F :=
  if p ∈ D.Ps then normLeBoundedContinuousFunction w.W (D.submoduleInProof_162 X p) (fun i => (D.s i.1 p).toNNReal) else D.a₂.toNNReal • D.IsAlgebraicCoeffCondition X

open Classical in
def ν (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) : w.CharZeroInjectiveCondition := suppIntegralIdentity (D.Ps ∪ D.P₂) (D.submoduleToNNReal X)

end AdjoinMembershipNeZeroScData
end ZeroFreeHalfPlane.Field.QuantitativeImpl
