module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial

section Defs
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g : ℕ}

def DerivationIntegralIdentityCondition (w : Derivation E K K → Fin g → K) (D : Derivation E K K) : Prop :=
  ∀ u, ∃ s, (fun a => D (w u a)) = w s

def SubmoduleSpanCondition_16 (w : Derivation E K K → Fin g → K) (p : Derivation E K K → Prop) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin g → E), ∀ t : Fin g → K,
    (∃ D, p D ∧ w D = t) ↔ t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a))

def MvPolynomialAevalCondition_27 {k : Type} [Field k] [Algebra k E] (F : IntermediateField k E) {n : Type} (ξ : n → K) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q ≠ 0 → ∃ x : n → E, (∀ l, x l ∈ F) ∧ eval x q ≠ 0 ∧
    ∀ q' : MvPolynomial n E, aeval ξ q' = 0 → eval x q' = 0
end Defs

def ArithmeticEffectiveFormCondition_10 : Prop :=
  ∀ G G' : ℕ → ℕ, Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G' → Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition →
    Arithmetic.V.EffectiveForm.Field.MvPolynomialSpecialisesCondition → Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 G (Arithmetic.V.EffectiveForm.atSum G) →
    NumberFieldMvPolynomialCondition_22 G' (Arithmetic.V.EffectiveForm.atSum G')

def CharZeroMvPolynomialCondition : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
  ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.Point K), ω.AevalCondition o ξ → P.SrcCompatAevalIffTgtData ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    SubmoduleSpanCondition_16 (fun (D : Derivation E K K) a => ω.value a o ξ D) (fun _ => True) →
    ∀ p q s : G.Point E, P.Specialises E p → P.Specialises E q → P.Specialises E s → P.Specialises E (p - q + s)

def CorollariesLogCotangentCondition_9 : Prop := CharZeroMvPolynomialCondition → ∀ A B, NumberFieldMvPolynomialCondition_22 A B → NumberFieldMvPolynomialCondition_39 A B

def SubgroupOfCondition_4 : Prop := ∀ A B, NumberFieldMvPolynomialCondition_39 A B → subgroupOfInProof

def CharZeroMvPolynomialCondition_18 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
  ∀ (ω : LogForms ρ) (E K : Type) [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.AevalCondition o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ (s : K) (μ : Fin ω.g → E), (∀ v : Derivation E K K, v s = ∑ a, μ a • ω.value a o ξ v) →
    ∀ v : Derivation E K K, v s = 0

def CharZeroMvPolynomialCondition_19 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
  ∀ ω : LogForms ρ, ω.ValuationIdentityElimCondition → ω.Closed →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.AevalCondition o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    let w := fun (D : Derivation E K K) a => ω.value a o ξ D
    SubmoduleSpanCondition_16 w (DerivationIntegralIdentityCondition w) ∧ ∃ C : IntermediateField E K,
      (∀ D, DerivationIntegralIdentityCondition w D ↔ ∀ f ∈ C, D f = 0) ∧ ∀ f, (∀ D, DerivationIntegralIdentityCondition w D → D f = 0) → f ∈ C

def CorollariesLogCotangentCondition_3 : Prop := CharZeroMvPolynomialCondition_18 → CharZeroMvPolynomialCondition_19

def CharZeroMvPolynomialCondition_6 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
  ∀ (ω : LogForms ρ) (_ : ω.GroupLaw), ω.Closed →
  ∀ (E C K : Type) [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.AevalCondition o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E), (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value a o ξ v = 0) →
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.AevalCondition o' y ∧
      ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value a o' y D') = n • ∑ a, lam i a • ω.value a o ξ D

def ModelIntermediateFieldCondition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
  ∀ ω : LogForms ρ, (∀ b, ω.Λ b = ∅) →
  ∀ (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] (o : Fin (r + 1)) (y : Fin (r + 1) → C), ω.AevalCondition o y →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E),
    let w := fun (D : Derivation E C C) i => ∑ a, lam i a • ω.value a o y D
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, DerivationIntegralIdentityCondition w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ¬ MvPolynomialAevalCondition_27 F y

def IntegralCondition_2 : Prop := AbcStatement.IsCMConditionCurvesCondition → ModelIntermediateFieldCondition

def NumberFieldMvPolynomialCondition_144 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
  ∀ (ω : LogForms ρ) (_ : ω.GroupLaw), ω.ValuationIdentityElimCondition → ω.Closed → (∀ b, ω.Λ b = ∅) →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.AevalCondition o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ F : IntermediateField k E, FiniteDimensional k F → MvPolynomialAevalCondition_27 F ξ →
    SubmoduleSpanCondition_16 (fun (D : Derivation E K K) a => ω.value a o ξ D) fun _ => True

def CorollariesLogCotangentCondition_10 : Prop := CharZeroMvPolynomialCondition_19 → CharZeroMvPolynomialCondition_6 → ModelIntermediateFieldCondition → NumberFieldMvPolynomialCondition_144

def GroupConditionCondition_2 : Prop := NumberFieldMvPolynomialCondition_144 → CharZeroMvPolynomialCondition → GroupCondition

end Corollaries.LogCotangent
