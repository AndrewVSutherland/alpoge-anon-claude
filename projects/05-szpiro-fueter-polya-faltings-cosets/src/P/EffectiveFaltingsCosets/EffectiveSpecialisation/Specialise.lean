module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Closed
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

def specialise {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

def IntermediateFieldAdjoinCondition_2 (g : ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {r : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : MvPolynomialHomogeneousIsData_2 ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Arithmetic.V.EffectiveForm.Bounded g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧
  (∀ i, ∃ q, Arithmetic.V.EffectiveForm.Bounded g q ∧ specialise θ q = ρ i) ∧
  ∀ a b l, ∃ q, Arithmetic.V.EffectiveForm.Bounded g q ∧ specialise θ q = ω.c a b l

def NumberFieldMvPolynomialCondition_79 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : MvPolynomialHomogeneousIsData_2 ρ, IntermediateFieldAdjoinCondition_2 g θ ρ ω →
    ∀ (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ), Arithmetic.V.EffectiveForm.Bounded g q → 0 < e →
    e ≤ g → (specialise θ q).IsHomogeneous e →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → aeval z (specialise θ q) ≠ 0 →
      logHeight z ≤ A g * sumInProof_2 z (aeval z (specialise θ q)) e +
        B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldMvPolynomialCondition_22 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : MvPolynomialHomogeneousIsData_2 ρ, ω.ClosedImpl → IntermediateFieldAdjoinCondition_2 g θ ρ ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 →
      (∀ i, aeval z (ρ i) = 0) → ¬ ω.ArithmeticActionCondition (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ArithmeticEffectiveFormCondition_22 : Prop :=
  ∀ G G' : ℕ → ℕ, Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G' → Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition →
    Arithmetic.V.EffectiveForm.Field.CharZeroMvPolynomialCondition_5 → Arithmetic.V.EffectiveForm.Field.MvPolynomialSpecialisesCondition → Arithmetic.V.EffectiveForm.Field.ArithmeticRelativeFormCondition_2 →
    Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.Field.FamGenCondition →
    Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.Field.FamAlgOfSizeCondition →
    Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 G (Arithmetic.V.EffectiveForm.atSum G) →
    NumberFieldMvPolynomialCondition_79 G' (Arithmetic.V.EffectiveForm.atSum G')

def ArithmeticEffectiveFormCondition_10 : Prop :=
  ∀ G G' : ℕ → ℕ, Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G' → Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition →
    Arithmetic.V.EffectiveForm.Field.MvPolynomialSpecialisesCondition → Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 G (Arithmetic.V.EffectiveForm.atSum G) →
    NumberFieldMvPolynomialCondition_22 (Arithmetic.V.EffectiveForm.atSum G')

end Corollaries.GeneratedCotangent
