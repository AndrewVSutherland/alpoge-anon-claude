module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.NumberFieldMvPolynomialCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent Arithmetic.V

structure LogForms.DerivDerivationVolumeMinorData {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : LogForms ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) where
  mvPolynomialInProof_35 : ω.AevalCondition o ξ
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation k K K)
  e : Fin n → Fin ω.g → k
  independent : LinearIndependent k e
  integrableEqExp : ∀ i a, ω.value a o ξ (D i) = algebraMap k K (e i a)
  regular : ∀ b, ω.Λ b = ∅ → ∀ i l, D i (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def LogForms.MatrixDerivationCondition {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)
    {K : Type} [Field K] [Algebra k K] (ξ : Fin (r + 1) → K)
    (Q : ∀ (F : Type) [Field F] [NumberField F], Arithmetic.V.PointImpl K F → ℝ → Prop) : Prop :=
  ∃ A : ℝ, ∀ ε > (0 : ℝ), ∃ 𝒢 : Finset K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ z : Arithmetic.V.PointImpl K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
      t ≤ ε * logHeight (fun l => z.val (ξ l)) + A * ω.heightOneSpectrumValuation_2 (fun l => z.val (ξ l)) +
        C * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldMvPolynomialCondition_67 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous ρ → ∀ (ω : LogForms ρ) (_ : ω.GroupLaw), ω.ValuationIdentityElimCondition → ω.Closed →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ξ →
      Nonempty (ω.DerivDerivationVolumeMinorData o ξ)

def CorollariesLogCotangentCondition_8 : Prop := AddSubgroupPointCondition → PointGeneratesCondition → NumberFieldMvPolynomialCondition_67

def UnivCondition_5 : Prop := PairNumberFieldCondition_2 Set.univ fun C L => C * (1 + L)

def AlgebraicNumbersPlaceCondition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ (ω : LogForms ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.DerivDerivationVolumeMinorData o ξ), ∀ (B : Type) [Finite B] (u : B → K) (i : B → Fin Φ.n), (∀ β, Φ.D (i β) (u β) ≠ 0) →
    ω.MatrixDerivationCondition ξ fun F _ _ z t => ∃ a b, t = infinitePlaceMult (fun β : Option B => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β))
      (fun β (_ : Unit) => β.elim 1 fun β => z.val (u β)) a b

def UnivConditionCondition : Prop := UnivCondition_5 → AlgebraicNumbersPlaceCondition

def NumberFieldMvPolynomialCondition_132 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ (ω : LogForms ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.DerivDerivationVolumeMinorData o ξ), ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → ω.ValuationSubringAlgebraMapCondition_8 o ξ σ → ∃ N : ℕ, ω.MatrixDerivationCondition ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      t = ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) +
        ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
          N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def CorollariesLogCotangentCondition_16 : Prop := AlgebraicNumbersPlaceCondition → NumberFieldMvPolynomialCondition_132

def NumberFieldMvPolynomialCondition_133 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ (ω : LogForms ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.DerivDerivationVolumeMinorData o ξ), ω.ValuationIdentityElimCondition → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ (ι' : Type) [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k),
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), MvPolynomialAevalCondition_3 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ω.MatrixDerivationCondition ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

def CorollariesLogCotangentCondition_21 : Prop := AlgebraicNumbersPlaceCondition → NumberFieldMvPolynomialCondition_133

def NumberFieldMvPolynomialCondition_155 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ (ω : LogForms ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.DerivDerivationVolumeMinorData o ξ), ω.ValuationIdentityElimCondition → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ s : MvPolynomial (Fin (r + 1)) k,
    aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ω.MatrixDerivationCondition ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def CorollariesLogCotangentCondition_15 : Prop := AlgebraicNumbersPlaceCondition → NumberFieldMvPolynomialCondition_133 → NumberFieldMvPolynomialCondition_155

def SubgroupOfCondition : Prop := NumberFieldMvPolynomialCondition_67 → NumberFieldMvPolynomialCondition_132 → NumberFieldMvPolynomialCondition_155 → subgroupOfInProof → NumberFieldMvPolynomialCondition_72

def SubgroupOfCondition_3 : Prop := NumberFieldMvPolynomialCondition_67 → NumberFieldMvPolynomialCondition_132 → NumberFieldMvPolynomialCondition_133 → subgroupOfInProof → NumberFieldMvPolynomialCondition_65

def CorollariesLogCotangentCondition_26 : Prop := NumberFieldMvPolynomialCondition_67 → NumberFieldMvPolynomialCondition_62

end Corollaries.LogCotangent
