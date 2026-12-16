import P.EffectiveAbelianVarieties.ComputableUniformBounds.ValuationComputableCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (ZmultiplesCarrier (Fin g)))

def ActionCondition (q : ℕ) (F : V (Fin g) → ℂ) : Prop := OpensDifferentiableAtToMulData Ω q F ∧ ∀ l ∈ L, algebraicIndependentEqZero q (existsEncArr l) F = F

noncomputable def isOfFinOrderEqValuationIdentity (r : ℕ) (t : ZmultiplesCarrier (Fin g)) (a : V (Fin g)) : ℂ := algebraicIndependentEqZero 1 (existsEncArr t) (intermediateFieldInProof Ω) ((r : ℝ) • a)

variable {L}

def MatrixAlgCondition (u : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ L)) (n : ℕ) (a a' : ZmultiplesCarrier (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : ZmultiplesCarrier (Fin g)) = ((n : ℚ)⁻¹ • a' : ZmultiplesCarrier (Fin g))

def ActionCondition_2 (σ : RingAut ℂ) (u : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ L)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', MatrixAlgCondition u n a a' → σ (F (existsEncArr a)) = F' (existsEncArr a')

end

structure SubgroupRingAutMatrixActionData (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (ZmultiplesCarrier (Fin g))
  action : Γ →* AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ lattice)
  pNeEval : subringMvPolynomial Ω
  ne_zero : k ≠ 0
  le : lattice ≤ submoduleInProof_19 _
  exponent : ∀ l ∈ submoduleInProof_19 _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', MatrixAlgCondition (action σ) n a a' → MatrixAlgCondition (action σ) n b b' →
    σ.1 (ex (subIsSymm a b : ℚ)) = ex (subIsSymm a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', ActionCondition Ω lattice (r ^ 2) F ∧ ActionCondition Ω lattice (r ^ 2) F' ∧
    ActionCondition_2 σ.1 (action σ) F F'

namespace SubgroupRingAutMatrixActionData
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : SubgroupRingAutMatrixActionData g k Γ)

def isLocalRingIdentity : Set (ZmultiplesCarrier (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def MvPolynomialTotalDegreeCondition_7 (r : ℕ) : Prop := ∀ F, ActionCondition X.Ω X.lattice (r ^ 2) F →
  (∀ a : ZmultiplesCarrier (Fin g), (a : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity → F (existsEncArr a) = 0) → F = 0

structure LinearMatrixAdjointActionData (p : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, mapsToIdentity X.Ω (existsEncArr (p a)) = N *ᵥ mapsToIdentity X.Ω (existsEncArr a)
  adjoint : ∀ a b, subIsSymm (p a) b = subIsSymm a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  intermediateFieldAlgebraicNumbers : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end SubgroupRingAutMatrixActionData

def ComputableNumberFieldCondition_6 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K),
  dim A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : SubgroupRingAutMatrixActionData (8 * dim A) 1 Γ), Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : MatrixMvPolynomialMatrixZeroLocus A | IsOfFinAddOrder P ∧ ∀ s : DualCondition K, s • P = P}.encard ≤ X.isLocalRingIdentity.encard

def IndexEncardCondition : Prop := ∀ g Γ (X : SubgroupRingAutMatrixActionData g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : SubgroupRingAutMatrixActionData (g * Γ.index) 1 ⊤, X.isLocalRingIdentity.encard ≤ Y.isLocalRingIdentity.encard

def PrimeIsAlgClosedCondition_2 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : SubgroupRingAutMatrixActionData g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.MvPolynomialTotalDegreeCondition_7 r → ∃ p, X.LinearMatrixAdjointActionData p (H t).factorial ∧
    ∀ y ∈ X.isLocalRingIdentity, ∃ a, (H t).factorial • y = (p a : ZmultiplesCarrier (Fin g))

def EncardCondition_2 : Prop := ∀ g k c Γ (X : SubgroupRingAutMatrixActionData g k Γ) p, c ≠ 0 → X.LinearMatrixAdjointActionData p c →
  ∃ g' < g, ∃ Y : SubgroupRingAutMatrixActionData g' (k * k * c) Γ,
    {y ∈ X.isLocalRingIdentity | ∃ a, y = (p a : ZmultiplesCarrier (Fin g))}.encard ≤ Y.isLocalRingIdentity.encard

def ComputableEvenCondition : Prop := ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∃ r B : ℕ → ℕ,
  (Computable e → Computable₂ C → Computable r ∧ Computable B) ∧ ∀ t, r t ≠ 0 ∧ Even (r t) ∧
    ∀ g k (X : SubgroupRingAutMatrixActionData g k ⊤), g + k ≤ t → X.MvPolynomialTotalDegreeCondition_7 (r t) → X.isLocalRingIdentity.encard ≤ B t

end ExplicitAbelianVarieties
