import P.TranscendenceValuations.ValuationLemmas.FderivIdentity
import P.TranscendenceValuations.FunctionFieldHeights.ValuationIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField ValuationLemmas
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def subringMvPolynomial_2 {σ : Type} (P : MvPolynomial σ Ω) (A : Set Ω) : Prop := ∀ α, P.coeff α ∈ A
def aMemE (G : Finset (MvPolynomial ι Ω)) : Set Ω := {a | ∃ g ∈ G, ∃ α, a = g.coeff α}
def IsIntegralCondition_2 (G : Finset (MvPolynomial ι Ω)) (J : Set (MvPolynomial ι Ω)) : Prop := ∀ A : Subring Ω, aMemE G ⊆ A →
  ∀ P ∈ J, subringMvPolynomial_2 P A → ∃ a : MvPolynomial ι Ω → MvPolynomial ι Ω, (∀ g, subringMvPolynomial_2 (a g) A) ∧ P = ∑ g ∈ G, a g * g
def BelowValuationSubringCondition (τ : Ω ≃ₐ[k] Ω) (E : IntermediateField k Ω) : Prop := ∀ a, τ a ∈ E ↔ a ∈ E
def BelowInProof (k : Type) [Field k] [Algebra k Ω] (x : ι → Ω) (V O : ValuationSubring Ω) : Prop :=
  ∀ a, IsIntegral (coeffIffRange k x) a → V.valuation a < 1 → O.valuation a < 1
def MvPolynomialAevalCondition_7 (E : IntermediateField k Ω) (O V : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) : Prop :=
  (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ j, x j ∈ V) ∧ ∃ w : Fin m → MvPolynomial ι k, MvPolynomialCoeffCondition_4 V E fun a => aeval x (w a)
def KInProof (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) (h : MvPolynomial ι k) : Prop :=
  ∃ V, MvPolynomialAevalCondition_7 E O V x m ∧ V.valuation (aeval x h) = 1
def RingExpCharProveClosedDistance (E : IntermediateField k Ω) (a : Ω) : Prop := ∃ r : ℕ, a ^ ringExpChar k ^ r ∈ E
def proveClosedDistanceConstraints (E : IntermediateField k Ω) : IntermediateField k Ω := (algebraicClosure E Ω).restrictScalars k
theorem proveClosedDistanceConstraintsIff {E : IntermediateField k Ω} {a : Ω} : a ∈ proveClosedDistanceConstraints E ↔ IsAlgebraic E a := by
  unfold proveClosedDistanceConstraints; rw [mem_restrictScalars]; exact mem_algebraicClosure_iff

structure ErgodicMeasurableCondition (R : Type) [CommRing R] where
  φ : R →+* R
  I : Ideal R
  ε : ℕ → Ideal R → ℕ
  dim : Ideal R → ℕ
  B : ℕ
  N : ℕ
  maps : I ≤ I.comap φ
  zero : ∀ D : Ideal R, D.IsPrime → I ≤ D → ε 0 D = 1
  add : ∀ (a b : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε (a + b) D = ε a D * ε b ((Ideal.comap φ)^[a] D)
  pos : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → 0 < ε a D
  le : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε a D ≤ B ^ a
  mono : ∀ (a : ℕ) (D D' : Ideal R), D.IsPrime → D'.IsPrime → I ≤ D → D ≤ D' → ε a D ≤ ε a D'
  idealMembership_2 : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D →
    ∃ ρ ∉ D, ∀ D' : Ideal R, D'.IsPrime → D ≤ D' → ρ ∉ D' → ε a D' = ε a D
  dim_le : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim D ≤ N
  hDimIdentity : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim (D.comap φ) = dim D
  dimStrictBound : ∀ D D' : Ideal R, D.IsPrime → D'.IsPrime → I ≤ D → D < D' → dim D' < dim D

namespace TwoLeIdealMvPolynomialTrdegData
variable (S : TwoLeIdealMvPolynomialTrdegData k)
def AlgImpl (Ω : Type) [Field Ω] [Algebra k Ω] : Prop := ∀ x : S.ι → Ω, S.GeneralPositionImpl x → Algebra.IsAlgebraic (S.detIdentity_2 x) Ω
def detLog (l : ℕ) (D : Ideal S.R) : ℕ := sInf {e | S.Loc l D e}
def idealInProof_3 : Set (Ideal S.R) := S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}
def subgroupInProof_52 (y : ℤ → S.ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) := Subgroup.closure {σ | S.ValuationSubringMvPolynomial y fun b => σ ∘ y b}
def matrixPowerSeries (y : ℤ → S.ι → Ω) : IntermediateField k Ω := fixedField (S.subgroupInProof_52 y)
def intermediateFieldInProof (y : ℤ → S.ι → Ω) : IntermediateField k Ω := proveClosedDistanceConstraints (S.matrixPowerSeries y)
structure MvPolynomialMemEvalIsPrimeData (y : ℤ → S.ι → Ω) (G : Finset (MvPolynomial S.ι Ω)) : Prop where
  mem : aMemE G ⊆ S.matrixPowerSeries y
  zero : ∀ g ∈ G, eval (y 0) g = 0
  fix : ∀ τ : Ω ≃ₐ[k] Ω, ∀ g ∈ G, (∀ σ ∈ S.subgroupInProof_52 y, eval (σ ∘ y 0) (MvPolynomial.map (τ : Ω →+* Ω) g) = 0) →
    ∀ α, τ (g.coeff α) = g.coeff α
  div : IsIntegralCondition_2 G {P | subringMvPolynomial_2 P (S.matrixPowerSeries y) ∧ eval (y 0) P = 0}
def ValuationSubringIntermediateField (y : ℤ → S.ι → Ω) (D : Ideal S.R) : Prop := ∃ O : ValuationSubring Ω, OverValuationCondition O (y 0) D ∧ ∀ a ∈ S.intermediateFieldInProof y, a ∈ O
def isPrimeInProof_10 (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : S.ι → Ω) : Set (S.ι → Ω) :=
  {x' | colLeSpan E x' = colLeSpan E x ∧ ∃ l, x' ∈ S.isOpenMemTarget O l x}
end TwoLeIdealMvPolynomialTrdegData

end
end ValuationHeightToolkit
