module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.NumberFieldMvPolynomialCondition2
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralAt

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial Pointwise

structure UltrafilterTendstoTendstoCharZero : Type 1 where
  k : Type
  [field : Field k]
  [numberField : NumberField k]
  r : ℕ
  ι : Type
  ρ : ι → MvPolynomial (Fin (r + 1)) k
  homogeneous : Homogeneous ρ
  ω : LogForms ρ
  G : ω.GroupLaw
  spanning : ω.ValuationIdentityElimCondition
  closed : ω.Closed
  E : Type
  [eLeK : Field E]
  [algebra : Algebra k E]
  [closure : IsAlgClosure k E]

attribute [instance] UltrafilterTendstoTendstoCharZero.field UltrafilterTendstoTendstoCharZero.numberField UltrafilterTendstoTendstoCharZero.eLeK UltrafilterTendstoTendstoCharZero.algebra UltrafilterTendstoTendstoCharZero.closure

def NumberFieldCondition {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∀ s ∈ H, ∃ s' ∈ H, m • s' = s

def PolynomialCondition_3 (F : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, j ≠ 0 → ∃ (a b : Polynomial ℤ) (R : ℤ), R ≠ 0 ∧ a * F + b * (Polynomial.X ^ j - 1) = Polynomial.C R

def RootExplicitBoundsCondition {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (q : ℕ) (τ : E ≃ₐ[k] E) :
    Prop :=
  (∀ a, a ∈ O ↔ τ a ∈ O) ∧ ∀ a ∈ O, O.valuation (τ a - a ^ q) < 1

def ValuationCondition_17 {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (p : ℕ) (I : Set (E ≃ₐ[k] E)) :
    Prop :=
  {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ}.Finite

namespace UltrafilterTendstoTendstoCharZero
variable (S : UltrafilterTendstoTendstoCharZero) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def arithmeticActionImpl (τ : S.E ≃ₐ[S.k] S.E) : Module.End ℤ (S.G.Point S.E) :=
  (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E)).toIntLinearMap

def const (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] :
    S.G.Point S.E →+ S.G.Point K :=
  S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K)

def homogeneousRestrictScalars (D : Derivation S.E K K) (P : S.G.Point K) (a : Fin S.ω.g) : K :=
  S.G.natDegreeIdentity S.homogeneous a (D.restrictScalars S.k) P

def GeneratesInProof (P : S.G.Point K) : Prop :=
  ∃ o ξ, S.ω.AevalCondition o ξ ∧ P.SrcCompatAevalIffTgtData ξ ∧ IntermediateField.adjoin S.E (Set.range ξ) = ⊤

def supportMatrix (P : S.G.Point K) : Set (S.G.Point S.E) := {p | P.Specialises S.E p}

def addSubgroupPoint (P : S.G.Point K) : AddSubgroup (S.G.Point S.E) := AddAction.stabilizer (S.G.Point S.E) (S.supportMatrix P)

def MvPolynomialIsHomogeneousCondition_8 (A : Set (S.G.Point S.E)) (δ : S.G.Point K) : Prop :=
  ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → (∀ p ∈ A, aeval p.1.rep q = 0) →
    aeval δ.1.rep q = 0

def MvPolynomialEvalCondition_8 (P : S.G.Point K) (A : Set (S.G.Point S.E)) : Prop := A ⊆ S.supportMatrix P ∧ S.MvPolynomialIsHomogeneousCondition_8 A P

def StepSubmoduleSystemCondition (P : S.G.Point K) (δ : S.G.Point L) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∀ D : Derivation S.E L L, ∑ a, lam a • S.homogeneousRestrictScalars D δ a = 0

def AddSubgroupOfFiniteIndexCondition (H₀ H : AddSubgroup (S.G.Point S.E)) : Prop :=
  H₀ ≤ H ∧ (H₀.addSubgroupOf H).FiniteIndex ∧ NumberFieldCondition H₀ ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.Point K₀), S.GeneratesInProof Z ∧ S.supportMatrix Z = H₀

def FamIsAlgebraicCondition (O : ValuationSubring S.E) (x : Fin (S.r + 1) → S.E) : Prop :=
  (∀ l, x l ∈ O) ∧ ∃ o, S.ω.Λ o = ∅ ∧ O.valuation (x o) = 1

def Integral (O : ValuationSubring S.E) (p : S.G.Point S.E) : Prop := ∃ x, p.SrcCompatAevalIffTgtData x ∧ S.FamIsAlgebraicCondition O x

def ArithmeticActionToGrpCondition (O : ValuationSubring S.E) (p q : S.G.Point S.E) : Prop :=
  ∃ x y, p.SrcCompatAevalIffTgtData x ∧ q.SrcCompatAevalIffTgtData y ∧ S.FamIsAlgebraicCondition O x ∧ ∀ l, O.valuation (x l - y l) < 1

def MvPolynomialSubtypeCondition (O : ValuationSubring S.E) : Prop :=
  (∀ j l α, algebraMap S.k S.E ((S.G.law j l).coeff α) ∈ O) ∧ S.Integral O 0 ∧
    ∀ (p q : S.G.Point S.E) x y, p.SrcCompatAevalIffTgtData x → q.SrcCompatAevalIffTgtData y → S.FamIsAlgebraicCondition O x → S.FamIsAlgebraicCondition O y →
      ∃ j, S.FamIsAlgebraicCondition O fun l => aeval (Sum.elim x y) (S.G.law j l)

end UltrafilterTendstoTendstoCharZero
end Corollaries.LogCotangent
