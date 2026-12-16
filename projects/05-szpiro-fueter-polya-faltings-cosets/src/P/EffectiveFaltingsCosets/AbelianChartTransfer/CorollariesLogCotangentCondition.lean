module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.AmpleCotangent

def UltrafilterTendstoTendstoCharZero.MvPolynomialIsHomogeneousCondition_23 (S : UltrafilterTendstoTendstoCharZero) {ι : Type} (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ (f : MvPolynomial (Fin (S.r + 1)) S.k) (e : ℕ), f.IsHomogeneous e →
    ((∀ P : S.G.Point S.E, aeval P.1.rep f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ₁))

def MvPolynomialHomogeneousCondition_8 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IntermediateFieldAdjoinCondition_4 o ζ → ∀ (ι : Type) (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k),
    Homogeneous ρ₁ → S.MvPolynomialIsHomogeneousCondition_23 ρ₁ → ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b,
      Tangent ρ₁ x y → x b = 1 → y b = 0 → ∀ c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k,
      (∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0) →
        ∑ l, aeval x (c l) * y l = 0

variable (G : ℕ → ℕ)

def NumberFieldIntermediateField_25 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ), IntermediateField.adjoin ℚ {θ} = ⊤ →
    Exceptional g (fun _ : Unit => θ) → r ≤ g → ∃ N : ℕ, N ≠ 0 ∧ ∀ p : MvPolynomial (Fin (r + 1)) k,
      p.totalDegree ≤ g → coeffHeight p ≤ g → Sized (G g) θ (C (N : k) * p)

def MvPolynomialLawCondition_3 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IntermediateFieldAdjoinCondition_4 o ζ → ∀ (g m n : ℕ) (θ : S.k)
    (ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
    IntermediateField.adjoin ℚ {θ} = ⊤ → Exceptional g (fun _ : Unit => θ) → m + n + S.r ≤ g → Homogeneous ρ₁ →
    S.MvPolynomialIsHomogeneousCondition_23 ρ₁ → (∀ i, Sized g θ (ρ₁ i)) → (∀ j l, ∃ q, Bounded g q ∧
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = law j l) →
    (∀ (P Q : S.G.Point S.E) x y, P.SrcCompatAevalIffTgtData x → Q.SrcCompatAevalIffTgtData y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (law j l)) →
    ∃ (ω₁ : LogForms ρ₁) (G₁ : ω₁.GroupLaw) (e : S.G.Point S.E ≃+ G₁.Point S.E), ω₁.ValuationIdentityElimCondition ∧ ω₁.Closed ∧
      (∀ b, ω₁.Λ b = ∅) ∧ IntermediateFieldAdjoinCondition_2 (G g) θ ρ₁ ω₁ ∧ G₁.ArithmeticEffectiveFormCondition_3 g θ ∧ ω₁.IntermediateFieldAdjoinCondition_4 o ζ ∧
      ∀ P x, (e P).SrcCompatAevalIffTgtData x ↔ P.SrcCompatAevalIffTgtData x

def CorollariesLogCotangentCondition_17 : Prop := AddSubgroupPointCondition → NumberFieldMvPolynomialCondition_67 → MvPolynomialHomogeneousCondition_8
def CorollariesLogCotangentCondition_23 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → NumberFieldIntermediateField_25 G'
def CorollariesLogCotangentCondition_13 : Prop := NumberFieldMvPolynomialCondition_67 → MvPolynomialHomogeneousCondition_8 → ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → MvPolynomialLawCondition_2 G →
  NumberFieldIntermediateField_25 G → MvPolynomialLawCondition_3 G'

end Corollaries.LogCotangent
