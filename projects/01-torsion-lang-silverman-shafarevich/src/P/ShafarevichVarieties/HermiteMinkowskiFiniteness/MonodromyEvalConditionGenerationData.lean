import P.ShafarevichVarieties.SmallHeightTwists.ComponentsSummandData
import P.ShafarevichVarieties.NonIsotrivialFamilies.MvPolynomialTermMonomialIhaCases

noncomputable section

open Polynomial IntermediateField

namespace SmoothHypersurfaces

def ValuationCondition_2 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ : Ω → Ω) : Prop := ∀ x ∈ O, O.valuation (σ x - x) < 1

def ValuationSubringIdealCondition {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : Set K) (y : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ∀ σ : Ω ≃ₐ[K] Ω, ValuationCondition_2 O σ → σ y = y

def ValuationFilterCondition_3 (K : Type) [Field K] : Prop := ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K) (r : ℕ),
  T.Finite → ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧
    ∀ y : Ω, (minpoly K y).natDegree ≤ r → ValuationSubringIdealCondition T y → y ∈ M

def intermediateFieldRatFunc_2 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] : IntermediateField (RatFunc k) Ω :=
  adjoin (RatFunc k) {c : Ω | IsAlgebraic k c}

def CharZeroIsAlgClosureCondition_4 : Prop := ∀ (K E Ω : Type) [Field K] [Field E] [CharZero E] [Field Ω] [Algebra K E] [Algebra K Ω]
  [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosure E Ω] (valuationSubringRatFunc_4 : ValuationSubring E) (σ₀ : E ≃ₐ[K] E), ValuationCondition_2 valuationSubringRatFunc_4 σ₀ →
    ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), O.comap (algebraMap E Ω) = valuationSubringRatFunc_4 ∧ ValuationCondition_2 O σ ∧
      ∀ x, σ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x)

def PlaceSubmoduleCondition : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K)
  (s : Finset Ω), (∀ y ∈ s, ValuationSubringIdealCondition T y) → ∃ M : IntermediateField K Ω, M = adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) ∧
    FiniteDimensional K M ∧ IsGalois K M ∧ Module.finrank K M ≤ ∏ y ∈ s, (minpoly K y).natDegree.factorial ∧
    (∀ y ∈ M, ValuationSubringIdealCondition T y) ∧
      ∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap K M t ∈ O) → ∀ σ : M ≃ₐ[K] M, ValuationCondition_2 O σ → σ = 1

def SmoothHypersurfacesCondition_2 : Prop := ValuationFilterCondition_3 ℚ

def CharZeroFiniteDimensionalCondition_7 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [Algebra K₀ K] [FiniteDimensional K₀ K],
  ValuationFilterCondition_3 K₀ → ValuationFilterCondition_3 K

def ComputableIrreducibleCondition : Prop := ∀ S : Set ℂ, S.Finite →
  (∃ (s : ℕ) (U : Fin s → Set ℂ), (∀ a, IsOpen (U a) ∧ Convex ℝ (U a)) ∧ ⋃ a, U a = Sᶜ) ∧
  ∀ (f : ℂ → ℂ) (P : ℂ[X][X]), DifferentiableOn ℂ f Sᶜ → P.Monic → (∀ t ∉ S, P.eval₂ (evalRingHom t) (f t) = 0) →
    ∃ p : ℂ[X], ∀ t ∉ S, f t = p.eval t

structure ChartMvPolynomialChartAtSourceData (k : Type) {B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G]
    (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ) : Prop where
  transcendentalInProof_31 : Transcendental k x
  fixed : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}
  free : ∀ (φ : B →ₐ[k] ℂ) (g : G), φ x ∈ V → (∀ b, φ (ρ g b) = φ b) → g = 1

def NatDegreeElimVAddCondition {k B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] (x : B) (U : Set ℂ)
    (Φ : ℂ → B →ₐ[k] ℂ) : Prop := (∀ t ∈ U, Φ t x = t) ∧ ∀ b, DifferentiableOn ℂ (fun t => Φ t b) U

def IsOpenCondition_2 : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ), ChartMvPolynomialChartAtSourceData k ρ x V →
  (∀ t ∈ V, ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ NatDegreeElimVAddCondition x U Φ) ∧
    ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b)

def IsOpenConvexCondition_5 : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V U : Set ℂ), ChartMvPolynomialChartAtSourceData k ρ x V → IsOpen U → Convex ℝ U → U ⊆ V →
  (U.Nonempty → ∃ Φ : ℂ → B →ₐ[k] ℂ, NatDegreeElimVAddCondition x U Φ) ∧
    ∀ Φ Ψ : ℂ → B →ₐ[k] ℂ, NatDegreeElimVAddCondition x U Φ → NatDegreeElimVAddCondition x U Ψ → ∃ g, ∀ t ∈ U, ∀ b, Ψ t b = Φ t (ρ g b)

def EvalCondition_6 : Prop := ∀ S : Set ℂ, S.Finite → ∃ s : ℕ, ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B]
  [Algebra k B] [Group G] [Finite G] (ρ : G →* B ≃ₐ[k] B) (x : B), ChartMvPolynomialChartAtSourceData k ρ x Sᶜ → ∃ g : Fin s → G, ∀ b,
    (∀ i, ρ (g i) b = b) → ∃ p : ℂ[X], ∀ t ∉ S, ∃ φ : B →ₐ[k] ℂ, φ x = t ∧ φ b = p.eval t

def RatFuncIsAlgClosureCondition : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ s : ℕ,
    ∀ (M : IntermediateField (RatFunc k) Ω) [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M],
      (∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap (RatFunc k) M t ∈ O) →
        ∀ σ : M ≃ₐ[RatFunc k] M, ValuationCondition_2 O σ → σ = 1) →
      ∃ g : Fin s → M ≃ₐ[RatFunc k] M, ∀ y : M, (∀ i, g i y = y) → (y : Ω) ∈ intermediateFieldRatFunc_2 k Ω

def EquivPermCondition_7 : Prop := ∀ s r : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G] (g : Fin s → G),
  (∀ a : G, a ≠ 1 → ∃ (X : Type) (_ : Finite X) (f : G →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1) →
    Nat.card (Subgroup.closure (Set.range g)) ≤ b

def NumberFieldHeightOneSpectrum : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)) (r : ℕ), T.Finite →
    ∃ s : Finset Ω, (∀ y ∈ s, ValuationSubringIdealCondition T y) ∧ ∀ y : Ω, (minpoly (RatFunc k) y).natDegree ≤ r → ValuationSubringIdealCondition T y →
      y ∈ adjoin (RatFunc k) (s : Set Ω) ⊔ intermediateFieldRatFunc_2 k Ω

def FlatIntermediateFieldCondition : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ T' : Set k,
    T'.Finite ∧ ∀ c : algebraicClosure k Ω, (ValuationSubringIdealCondition T (c : Ω) → ValuationSubringIdealCondition T' c) ∧
      (minpoly k c).natDegree = (minpoly (RatFunc k) (c : Ω)).natDegree

def CharZeroIsAlgClosedCondition_58 : Prop := ∀ (k K Ω : Type) [Field k] [CharZero k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω] (M₁ M₂ : IntermediateField K Ω) (y : Ω), M₁ ≤ M₂ → y ∈ M₂ →
    y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c} → y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂}

def RatFuncCondition : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ], ValuationFilterCondition_3 k → ValuationFilterCondition_3 (RatFunc k)

def CharZeroIntermediateFieldCondition_21 : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → ValuationFilterCondition_3 K

def CosSinDistCondition : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → MvPolynomialSubtypeCondition O F → MvPolynomialSubtypeCondition O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

def MvPolynomialIsHomogeneousCondition_49 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (F : MvPolynomial (Fin n) L), 3 ≤ d → F.IsHomogeneous d →
  IsSmoothForm F → {g : GL (Fin n) L | subst g.val F = F}.Finite

def CharZeroIsAlgClosureCondition_7 : Prop := ∀ (n d : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Set K) (𝓕 : Set (MvPolynomial (Fin n) K)), 3 ≤ d → ValuationFilterCondition_3 K → T.Finite →
  (∀ F ∈ 𝓕, F.IsHomogeneous d ∧ ∀ O : ValuationSubring K, T ⊆ O → MvPolynomialSubtypeCondition O F) →
  (∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, ∃ g : GL (Fin n) Ω,
    MvPolynomial.map (algebraMap K Ω) F' = subst g.val (MvPolynomial.map (algebraMap K Ω) F)) →
      ∃ s ⊆ 𝓕, s.Finite ∧ ∀ F ∈ 𝓕, ∃ F₀ ∈ s, ∃ γ : GL (Fin n) K, F = subst γ.val F₀

structure MonodromyEvalConditionGenerationData : Prop where
  ratFunc_51 : CharZeroIsAlgClosureCondition_4
  hull : CharZeroIsAlgClosureCondition_4 → PlaceSubmoduleCondition
  hMap_222 : NumberFieldIsIntegralCondition → PlaceSubmoduleCondition → SmoothHypersurfacesCondition_2
  ratFunc_67 : CharZeroFiniteDimensionalCondition_7
  finsuppEqAdd : ComputableIrreducibleCondition
  ratFunc_66 : IsOpenCondition_2
  hMap_168 : IsOpenCondition_2 → IsOpenConvexCondition_5
  monodromy : ComputableIrreducibleCondition → IsOpenConvexCondition_5 → EvalCondition_6
  generation : EvalCondition_6 → RatFuncIsAlgClosureCondition
  ratFunc_62 : EquivPermCondition_7
  subgroupInProof_28 : PlaceSubmoduleCondition → RatFuncIsAlgClosureCondition → EquivPermCondition_7 → NumberFieldHeightOneSpectrum
  constants : CharZeroIsAlgClosureCondition_4 → FlatIntermediateFieldCondition
  irrational : CharZeroIsAlgClosedCondition_58
  hMap_177 : PlaceSubmoduleCondition → NumberFieldHeightOneSpectrum → FlatIntermediateFieldCondition → CharZeroIsAlgClosedCondition_58 → RatFuncCondition
  smoothHypersurfaces_7 : SmoothHypersurfacesCondition_2 → CharZeroFiniteDimensionalCondition_7 → RatFuncCondition → CharZeroIntermediateFieldCondition_21
  elimInProof_3 : MvPolynomialIsHomogeneousCondition_3 → CosSinDistCondition
  isAlgClosedCharZero : MvPolynomialIsHomogeneousCondition_3 → CosSinDistCondition → MvPolynomialIsHomogeneousCondition_49
  hMap_215 : MvPolynomialIsHomogeneousCondition_3 → CosSinDistCondition → MvPolynomialIsHomogeneousCondition_49 → CharZeroIsAlgClosureCondition_7
  generated : MvPolynomialIsHomogeneousCondition_3 → CharZeroIsAlgClosedCondition_25 → CharZeroIntermediateFieldCondition_21 → CosSinDistCondition → CharZeroIsAlgClosureCondition_7 → Quantitative.MvPolynomialTermMonomialIhaCases

theorem quantitativeInProof_28 (l : MonodromyEvalConditionGenerationData) (s : MvPolynomialIsHomogeneousCondition_3) (t : NumberFieldIsIntegralCondition) (p : CharZeroIsAlgClosedCondition_25) : CharZeroIntermediateFieldCondition_21 ∧ Quantitative.MvPolynomialTermMonomialIhaCases :=
  have h := l.hull l.ratFunc_51
  have a := l.smoothHypersurfaces_7 (l.hMap_222 t h) l.ratFunc_67 (l.hMap_177 h (l.subgroupInProof_28 h
    (l.generation (l.monodromy l.finsuppEqAdd (l.hMap_168 l.ratFunc_66))) l.ratFunc_62) (l.constants l.ratFunc_51) l.irrational)
  ⟨a, l.generated s p a (l.elimInProof_3 s) (l.hMap_215 s (l.elimInProof_3 s) (l.isAlgClosedCharZero s (l.elimInProof_3 s)))⟩

end SmoothHypersurfaces
