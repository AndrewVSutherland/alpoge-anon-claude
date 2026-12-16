import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.EffectiveVojtaInequality.DegreeOneCharPStep.WittVector2
import P.EffectiveVojtaInequality.DegreeOneTransfer.HkCastNonneg
import P.EffectiveVojtaInequality.DegreeOneCharPStep.WittVector

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

structure DataImpl (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (WittVectorSubfieldCarrier p)
  num : β → MvPolynomial α (WittVectorSubfieldCarrier p)
  ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  nStrictBound : 0 < n
  rangeIdentity_9 : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  hPowBound_30 : c ^ 3 ≤ k'
  hDenLeN : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  hTotalDegreeLeN : ∀ i, (ρ i).totalDegree ≤ N
  hValueNonneg_11 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  hSubfieldNeZero : aevalIdentityInl p (PrimeFieldClosure p) n (β := β) den ≠ 0
  T : MatrixCoeffCarrier (PrimeFieldClosure p) n (α ⊕ β) →ₗ[PrimeFieldClosure p] MatrixCoeffCarrier (PrimeFieldClosure p) n (α ⊕ β)
  topLeMapMatrix : ∀ F A, T (pull p (PrimeFieldClosure p) n .inl F * A) = pull p (PrimeFieldClosure p) n .inl F * T A
  T_one : T 1 = aevalIdentityInl p (PrimeFieldClosure p) n (β := β) den ^ n
  natDegreeLeAdd : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) → A ∈ submoduleDep p _ (PrimeFieldClosure p) ω δ →
    T A ∈ submoduleDep p _ (PrimeFieldClosure p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  submoduleDepSubfield : ∀ (b : ℕ) A, 1 ≤ b → A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b → EvalCondition p (PrimeFieldClosure p) n den num A →
    aevalIdentityInl p (PrimeFieldClosure p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      submoduleInProof_15 p (PrimeFieldClosure p) n b (rel p (PrimeFieldClosure p) n den num) * submoduleDep p _ (PrimeFieldClosure p) 1 (b + n * N * b : ℕ)
  primeCharP_2 : InjectiveSubmoduleDepCondition p (PrimeFieldClosure p) n
  monotoneWittVector : Arithmetic.V.UniformlyEncardCondition.PrimeCharPCondition_2
  specIdentity : PrimeCharPCondition_27

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : DataImpl p α β κ)

def subfieldInProof_12 : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α := (mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p _ (PrimeFieldClosure p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α)

def denInProof_2 : Pt p α D.Field := fun a =>
  WittVector.map (algebraMap (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field) (aevalIdentity p (fun _ : α => D.n) (PrimeFieldClosure p) a)

def wittVector_50 : WittVector p D.Field := Ring.inverse (mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 D.den)

def valuationIdentity_4 : Pt p (α ⊕ β) D.Field := Sum.elim D.denInProof_2 fun l => D.wittVector_50 * mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.num l)

def subfieldInProof_22 : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β) →ₐ[PrimeFieldClosure p] D.Field := ev (PrimeFieldClosure p) _ D.valuationIdentity_4

def isUnitGtElim (b : ℝ) : Submodule (PrimeFieldClosure p) D.Field := submoduleInProof_17 p (PrimeFieldClosure p) D.n (fun o : Option α => o.elim D.wittVector_50 D.denInProof_2) b

def evalEqZero_4 : Submodule (PrimeFieldClosure p) D.Field := submoduleInProof_57 p (PrimeFieldClosure p) D.n D.k fun i => mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.ρ i)

def LenSubfieldCondition (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.isUnitGtElim D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β), P ∈ submoduleDep p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ submoduleDep p _ _ 1 D.k ∧ R ∈ submoduleDep p _ _ 1 D.k ∧
      q ∈ Submodule.span (PrimeFieldClosure p) {D.subfieldInProof_22 P} * D.isUnitGtElim D.k ⊔ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ∧
      D.subfieldInProof_22 (P - aevalIdentityInl_2 p (PrimeFieldClosure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k

def valueEqZero_46 : Pt p (Option (β ⊕ κ)) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (aevalIdentity p _ (PrimeFieldClosure p)) (mvPolynomialInProof_88 D.den D.num D.ρ i)

def surjectiveIffValuation (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def eeInProof (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) + (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def dataAt (j : ℕ) : Submodule (PrimeFieldClosure p) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) :=
  submoduleSubfield_6 p D.n D.k' (mvPolynomialInProof_88 D.den D.num D.ρ) D.surjectiveIffValuation D.eeInProof D.τ D.bound j

def submoduleSubfield_9 : Submodule (PrimeFieldClosure p) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) := submoduleInProof_15 p (PrimeFieldClosure p) D.n D.k' D.valueEqZero_46

def mvPolynomialElimInr : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α →ₐ[PrimeFieldClosure p] MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool) := pull p (PrimeFieldClosure p) D.n fun a => .inl (.inl a)

def subfieldInProof_34 : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β) →ₐ[PrimeFieldClosure p] MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool) := pull p (PrimeFieldClosure p) D.n .inl

def matrixIdentity_59 : ℕ := (D.N + 2) * (D.k + 1)

def polynomialMvPolynomial_7 (a : ℕ) : ℕ := D.matrixIdentity_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixIdentity_59 * (D.H + 2) ^ D.len

def matrixIdentityLen : ℕ := 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len)

def mvPolynomialInProof_80 : ℕ := D.n * D.matrixIdentityLen

def ContainsSpecialLinearNumberField (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPolynomial_7 a), ∀ Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldInProof_12 ^ D.mvPolynomialInProof_80 * y →
    D.mvPolynomialElimInr Q ∈ (D.dataAt (3 * a) ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ)

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
