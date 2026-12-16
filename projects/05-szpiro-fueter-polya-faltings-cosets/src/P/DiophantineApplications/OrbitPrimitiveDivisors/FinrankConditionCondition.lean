module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition
public import P.DiophantineApplications.OrbitPrimitiveDivisors.CorollariesCondition
public import P.DiophantineApplications.OrbitPrimitiveDivisors.AevalConditionAevalCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain Module MvPolynomial AbcStatement Arithmetic.V.EffectiveForm FormMvPolynomialHomogeneousFormData

section Field

variable {F : Type} [Field F] {d : ℕ}

def FormCondition_2 [NumberField F] (g : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) : Prop :=
  d ≤ g ∧ ∀ e, TotalDegreeCoeffCondition_2 g (f.form e)

def MonicSeparableCondition_2 (f : FormMvPolynomialHomogeneousFormData F d) (β : F) (i : ℕ) (P : Polynomial F) : Prop :=
  P.Monic ∧ P.Separable ∧ P ∣ pNeTotalDegree (f.mvPolynomialInProof_110 β i) ∧
    ∀ s < i, IsCoprime P (pNeTotalDegree (f.mvPolynomialInProof_110 β s))

end Field

def FormConditionCondition_2 (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (α : Fin 2 → F) (β : F), 2 ≤ d → FormCondition_2 g f → ht β ≤ g →
    α ≠ 0 → ¬ f.FormCondition_3 α → f.AlgebraicClosureAlgebraicClosure β →
      ∀ n ≥ n₀, ∃ v, f.SupportedConditionCondition α β n v

def FormConditionCondition (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (α : Fin 2 → F) (β : F), 2 ≤ d → FormCondition_2 g f → ht β ≤ g →
    α ≠ 0 → ¬ f.FormCondition_3 α → f.ProjectivizationAlgebraicClosure β →
      ∀ n ≥ n₀, ∃ v, f.SupportedConditionCondition α β n v ∧ SupportedConditionValuationCondition v β (f.existsSubmoduleAnalyticAt α n)

def FinrankCondition_6 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → FormConditionCondition_2 F g (B g)

def FinrankCondition_7 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → FormConditionCondition F g (B g)

def NumberFieldCondition_27 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], FinrankDiscrCondition_3 g F →
    FormConditionCondition_2 F g (B g) ∧ FormConditionCondition F g (B g)

def PolynomialNatDegreeCondition_5 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : Polynomial ℤ) (α : ℤ), NatDegreeCoeffCondition_3 g f → 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∀ n ≥ B g, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def jumpInProof_5 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate99Pow (jump (jump (boxSumStep A))) 9

def NumberFieldMvPolynomialCondition_87 : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F),
    P.IsHomogeneous n → TotalDegreeCoeffCondition_2 g P → OpensCondition g (pNeTotalDegree P)

def NumberFieldFormConditionCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d), 1 ≤ d →
    FormCondition_2 g f → ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F,
      (∀ a, (q a).IsHomogeneous (d - 1) ∧ TotalDegreeCoeffCondition_2 (G g) (q a)) ∧
        ∀ k, ∑ j, q (k, j) * f.form j = X k ^ (d - 1 + d)

def LiftCondition_135 : Prop :=
  ∀ G G', Lift G G' → NumberFieldMvPolynomialCondition_87 → NumberFieldOpensConditionCondition G → NumberFieldFormConditionCondition G'

def NumberFieldFormConditionCondition_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d), 1 ≤ d →
    FormCondition_2 g f → ∀ x : Fin 2 → F, d * heightLogHeight_5 x ≤ heightLogHeight_5 (f.apply x) + G g

def LiftCondition_143 : Prop :=
  ∀ G G', Lift G G' → NumberFieldMvPolynomialCondition_37 → NumberFieldFormConditionCondition G → NumberFieldFormConditionCondition_3 G'

def NumberFieldFinrankCondition_284 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (α : Fin 2 → F),
    finrank ℚ F ≤ g → 2 ≤ d → FormCondition_2 g f → α ≠ 0 → ¬ f.FormCondition_3 α → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, heightLogHeight_5 (f.existsSubmoduleAnalyticAt α m) ≤ heightLogHeight_5 (f.existsSubmoduleAnalyticAt α N) + N * G g ∧
        (G g ≤ N → (2 : ℝ) ^ (N - G g) ≤ heightLogHeight_5 (f.existsSubmoduleAnalyticAt α N))

def LiftCondition_163 : Prop := ∀ G G', Lift G G' → NumberFieldFormConditionCondition_3 G → TopologicalSpaceDimCondition G → NumberFieldFinrankCondition_284 G'

def NumberFieldHeightOneSpectrum_67 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : ℕ → Fin 2 → F) (β : F) (N : ℕ),
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      logIdeal_2 T ≤ ∑ m ∈ Finset.range N, heightLogHeight_5 (x m) + N * (ht β + 1) ∧
        ∀ v ∉ T, ∀ m < N, x m 0 ≠ β * x m 1 → ¬ SupportedCondition v β (x m)

def SurjectiveCardCondition : Prop :=
  ∀ (P : Type) (Φ : P → P) (β : P), Function.Surjective Φ →
    (∀ y₁ y₂ y₃, IsFixedPtIsPeriodicPtTheory.CorollariesCondition_58 Φ y₁ → IsFixedPtIsPeriodicPtTheory.CorollariesCondition_58 Φ y₂ →
      IsFixedPtIsPeriodicPtTheory.CorollariesCondition_58 Φ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → False) →
    (∃ γ, Φ^[2] γ = β ∧ γ ≠ β) → ∀ D : ℕ, ∃ i ≤ D + 4, ∃ S : Finset P,
      (∀ p ∈ S, IsFixedPtIsPeriodicPtTheory.CorollariesCondition_79 Φ β i p) ∧ D ≤ S.card

def NumberFieldPolynomialCondition_26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F), 2 ≤ d →
    f.AlgebraicClosureAlgebraicClosure β → ∃ i ≤ 10, ∃ P : Polynomial F, 5 ≤ P.natDegree ∧ MonicSeparableCondition_2 f β i P

def CorollariesCondition_473 : Prop := SurjectiveCardCondition → NumberFieldPolynomialCondition_26

def NumberFieldAlgebraicClosureCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F), 2 ≤ d →
    f.ProjectivizationAlgebraicClosure β → ∀ i : ℕ, ∃ x : Fin 2 → AlgebraicClosure F, x ≠ 0 ∧
      f.AevalMvPolynomialCondition_2 β i x ∧ ∀ s < i, aeval x (f.mvPolynomialInProof_110 β s) ≠ 0

def NumberFieldAlgebraicClosureCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F), 2 ≤ d →
    f.ProjectivizationAlgebraicClosure β → ∃ i ≤ 8 * d + 12, ∃ s : Finset (AlgebraicClosure F),
      8 ≤ s.card ∧ ∀ a ∈ s, f.AevalConditionAevalCondition_3 β i a

def CorollariesCondition_466 : Prop := NumberFieldAlgebraicClosureCondition_2 → NumberFieldAlgebraicClosureCondition_3

def NumberFieldAlgebraicClosureCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F) (i : ℕ)
    (s : Finset (AlgebraicClosure F)), s.Nonempty → (∀ a ∈ s, f.AevalConditionAevalCondition_3 β i a) →
      ∃ P Q : Polynomial F, s.card ≤ P.natDegree ∧ MonicSeparableCondition_2 f β i P ∧
        pNeTotalDegree (f.mvPolynomialInProof_110 β i) = P * Q ∧ IsCoprime P Q

def MvPolynomialCondition_26 : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F) (i : ℕ), 1 ≤ d →
    pNeTotalDegree (f.mvPolynomialInProof_110 β i) ≠ 0

def NumberFieldFormConditionCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F) (i : ℕ),
    FormCondition_2 g f → ht β ≤ g → i ≤ g →
      OpensCondition (G g) (pNeTotalDegree (f.mvPolynomialInProof_110 β i)) ∧ OpensCondition (G g) (pNeTotalDegree (f.mvPolynomialInProof_90 i 1))

def CorollariesCondition_136 : Prop :=
  ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldMvPolynomialCondition_87 → NumberFieldMvPolynomialCondition_49 G → NumberFieldFormConditionCondition_2 G'

def NumberFieldPolynomialCondition_22 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F) (i : ℕ)
    (P : Polynomial F), 1 ≤ d → FormCondition_2 g f → ht β ≤ g → i ≤ g → MonicSeparableCondition_2 f β i P →
      OpensCondition (G g) P ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)), logIdeal_2 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          SupportedCondition v β (f.apply^[i] ![a, 1]) ∧ ∀ s < i, ¬ SupportedCondition v β (f.apply^[s] ![a, 1])

def LiftCondition_140 : Prop :=
  ∀ G G', Lift G G' → NumberFieldHeightOneSpectrum_12 → MvPolynomialCondition_26 → NumberFieldFormConditionCondition_2 G → DivisorsCardCondition_2 G →
    NumberFieldOpensConditionCondition_3 G → NumberFieldOpensConditionCondition_2 G → NumberFieldPolynomialCondition_22 G'

def NumberFieldPolynomialCondition_25 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F) (i : ℕ)
    (P Q : Polynomial F), 1 ≤ d → FormCondition_2 g f → ht β ≤ g → i ≤ g → P.Monic →
      pNeTotalDegree (f.mvPolynomialInProof_110 β i) = P * Q → IsCoprime P Q →
      ∃ S : Finset (HeightOneSpectrum (𝓞 F)), logIdeal_2 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) →
            SupportedConditionValuationCondition v β (f.apply^[i] ![a, 1])

def LiftCondition_173 : Prop :=
  ∀ G G', Lift G G' → NumberFieldHeightOneSpectrum_12 → MvPolynomialCondition_26 → NumberFieldFormConditionCondition_2 G → DivisorsCardCondition_2 G →
    NumberFieldOpensConditionCondition_3 G → NumberFieldOpensConditionCondition_2 G → NumberFieldPolynomialCondition_25 G'

def PolynomialOpensConditionCondition (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : Polynomial F), g₀ ≤ g → OpensCondition g P → P.Separable → ∀ x : F,
    P.eval x ≠ 0 → ((P.natDegree : ℝ) - 3) * ht x ≤ corollariesInProof_5 P x + G g ∧
      ((P.natDegree : ℝ) - 6) * ht x ≤ heightOneSpectrumValuation_14 P x + G g

def LiftNumberFieldCondition_2 : Prop :=
  ∀ G G', Lift G G' → NumberFieldNatDegreeCondition_2 → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    OpensConditionSeparableCondition F G g₀ → PolynomialOpensConditionCondition F G' g₀

def LiftNumberFieldCondition_5 : Prop :=
  ∀ G G', Lift G G' → NumberFieldAevalCondition → NumberFieldHeightOneSpectrum_67 → NumberFieldPolynomialCondition_26 → NumberFieldFinrankCondition_284 G →
    NumberFieldPolynomialCondition_22 G → ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      PolynomialOpensConditionCondition F G g → FormConditionCondition_2 F g (G' g)

def LiftNumberFieldCondition_3 : Prop :=
  ∀ G G', Lift G G' → NumberFieldAevalCondition → NumberFieldHeightOneSpectrum_67 → NumberFieldAlgebraicClosureCondition_3 → NumberFieldAlgebraicClosureCondition →
    NumberFieldFinrankCondition_284 G → NumberFieldPolynomialCondition_22 G → NumberFieldPolynomialCondition_25 G →
      ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
        PolynomialOpensConditionCondition F G g → FormConditionCondition F g (G' g)

def FinrankConditionCondition_3 : Prop :=
  ∀ B, NumberFieldCondition_16 → FinrankCondition_6 ℚ B → PolynomialNatDegreeCondition_5 B

end Corollaries.EffectiveNumberFieldBounds
