import P.TranscendenceValuations.CurvePlaces.CutOutInWeight
import P.TranscendenceValuations.CurvePlaces.Place

set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65
open MvPolynomial IntermediateField FunctionFieldHeights UniformBounds GT Set

section uniformMordellCountSharpEqRoot
variable (k E : Type) [Field k] [Field E] [Algebra k E] {Ω R ι α : Type} [Field Ω] [Field R] [Algebra Ω R] {n : ℕ}
def genusImpl : ℕ :=
  sInf {g | ∀ D : PlaceImpl k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : PlaceImpl k E), v.WithTopCondition (f i) (-D v)}
variable {E}
def Pt (Λ : Type) [CommRing Λ] [Algebra Λ R] [Algebra Λ E] (G : Finset R) (p : R → E) : Prop :=
  ∃ φ : Algebra.adjoin Λ (G : Set R) →ₐ[Λ] E, ∀ a, φ a = p a
def subalgebraMvPolynomial {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] (J : Set ι) (w : Valuation E Γ) (x : ι → E) : Prop := ∃ j ∈ J, ∀ i, w (x i) ≤ w (x j)
def countImpl (J : Set ι) (y : ι → E) : ℕ := {v : PlaceImpl k E | ¬ subalgebraMvPolynomial J v.val y}.ncard
def ArithmeticRelativeFormCarrier (z : Fin n → R) (D : Fin n → Derivation Ω R R) : Prop :=
  (⊤ : IntermediateField Ω R).FG ∧ IsTranscendenceBasis Ω z ∧ (Matrix.of fun i j => D i (z j)) = 1
def LogImpl (D : Fin n → Derivation Ω R R) (J : Set ι) (x : ι → R) (m : ℕ) (a : α → R) (f : R) : Prop :=
  ∀ O : ValuationSubring R, IsDiscreteValuationRing O → (∀ c : Ω, algebraMap Ω R c ∈ O) → ∃ (l : α) (u : Fin n → R),
    (subalgebraMvPolynomial J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation f ≤ O.valuation (a l * (Matrix.of fun i j => D i (u j) / u j).det ^ m)
variable (Ω) in
def DerivationLogCondition (J : Set ι) (x : ι → R) : Prop := ∃ (n : ℕ) (z : Fin n → R) (D : Fin n → Derivation Ω R R) (m : ℕ) (g : R),
  ArithmeticRelativeFormCarrier z D ∧ 0 < m ∧ g ≠ 0 ∧ LogImpl D J x m ![1] g ∧ ∀ i, LogImpl D J x m ![1] (g * z i)
variable (R) in
def CurvesImpl [Algebra k R] (q : ℕ → ∀ (E : Type) [Field E] [Algebra k E], (R → E) → Prop) : Prop :=
  ∃ (G : Finset R) (C : ℕ), ∀ (E : Type) [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E] (p : R → E), Pt k G p → q C E p
end uniformMordellCountSharpEqRoot

def IsCMCondition (q : ∀ (k Ω R ι β : Type) [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] [Fintype ι] [Fintype β], Set ι → (ι → R) → (β → R) → Prop) : Prop :=
  BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
    (∃ j ∈ J, x j ≠ 0) → Algebra.IsAlgebraic (adjoin k (range b)) Ω → q k Ω R ι β J x (algebraMap Ω R ∘ b)

def IsCMConditionIsAlgebraicCondition : Prop := IsCMCondition fun k Ω R _ _ _ _ _ _ _ _ _ J x b => Algebra.IsAlgebraic (adjoin Ω {c | ∃ i j, c = x i / x j}) R →
  ∀ n z (D : Fin n → Derivation Ω R R), ArithmeticRelativeFormCarrier z D → ∀ m > 0, ∀ (r s : ℕ) (a : Fin r → R) (f : Fin s → R), a ≠ 0 → (∀ i, LogImpl D J x m a (f i)) → ∀ ε > (0 : ℝ),
    CurvesImpl k R fun C E _ _ p => (ht k (p ∘ f) : ℝ) ≤ m * countImpl k J (p ∘ x) + ht k (p ∘ a) + ε * ht k (p ∘ x) + (C * (genusImpl k E + ∑ i, asIdealEqP k (p (b i))) : ℕ)
def IsCMConditionCurvesCondition : Prop := IsCMCondition fun k Ω R _ _ _ _ _ _ _ _ _ J x b => DerivationLogCondition Ω J x →
  CurvesImpl k R fun C E _ _ p => ht k (p ∘ x) ≤ (C * (2 * genusImpl k E + countImpl k J (p ∘ x) - 2 + ∑ i, asIdealEqP k (p (b i))) : ℕ)
def HyperbolicImpl : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ : ℕ), ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → GeneralType k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, asIdealEqP k (y i) ≤ B * (genusImpl k E - 1)
def NumberFieldMvPolynomialCondition_6 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ) (F : MvPolynomial (Fin N) k), F.IsHomogeneous d →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → ∀ ε > (0 : ℝ), ∃ (P : MvPolynomial (Fin N) k) (C : ℕ), P ≠ 0 ∧
    ∀ (E : Type) [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E] (y : Fin N → E), aeval y P ≠ 0 →
      (d - N - ε) * ht k y ≤ {v : PlaceImpl k E | d * v.logUniv_3 y < v.valuationIdentity (aeval y F)}.ncard + C * genusImpl k E

def NumberFieldIsGeneralTypeCondition : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG → GeneralType Ω R →
  (∀ G : Finset R, ∃ p : R → Ω, Pt Ω G p) → ∃ K : IntermediateField k R, GeneralType k K ∧ adjoin Ω (K : Set R) = ⊤ ∧
    Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, Pt Ω G p → p a ∈ range (algebraMap k Ω)
def ForAllDataPolynomialCondition : Prop := (∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E], aevalIdentity_3 k E = 2 - 2 * genusImpl k E) ∧
  ∀ (Ω R ι : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] [Fintype ι] [Nonempty ι] (x : ι → R), DerivationLogCondition Ω univ x ↔ GeneralType Ω R

def QuantitativeImpl : Prop := IsCMConditionIsAlgebraicCondition ∧ IsCMConditionCurvesCondition ∧ HyperbolicImpl ∧ NumberFieldMvPolynomialCondition_6 ∧ NumberFieldIsGeneralTypeCondition ∧ ForAllDataPolynomialCondition

end submoduleInProof_65
