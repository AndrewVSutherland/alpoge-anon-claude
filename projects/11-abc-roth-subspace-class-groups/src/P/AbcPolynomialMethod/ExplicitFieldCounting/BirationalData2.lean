import P.AbcPolynomialMethod.ExplicitFieldCounting.ExplicitBoundsExpCondition
import P.AbcPolynomialMethod.ExplicitFieldCounting.ComputableIterate
import P.AbcPolynomialMethod.NumberFieldPlaces.TowerConstants

section

noncomputable section
namespace Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
open NumberField MvPolynomial TrivSqZeroExt Arithmetic.V.EffectiveForm
open Fintype (card)

def matrixInProof_74 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff i

def polynomialUniv {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff i

def evalIdentity_3 {ι A : Type} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A := inl (y i) + inr (v i)

structure lamInProof {F : Type} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ), s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) →
    θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

def LamNormedFieldCondition : Prop := ∀ B : ℕ, 0 < B → lamInProof (NormedField.toAbsoluteValue ℂ) B (1 / B) ∧
  ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ), IsNonarchimedean w → lamInProof w B (w B.factorial)

def MvPolynomialBoundedDegreeCondition_16 : Prop := ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ), Bounded g H →
  ∃ R : MvPolynomial τ ℤ, Bounded ((2 * (d + g) + 1) ^ 2) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = matrixInProof_74 z → aeval y R = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H

def MvPolynomialAevalCondition_31 : Prop := ∀ (A : Type) [CommRing A],
  (∀ (ι : Type) [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ),
    aeval (evalIdentity_3 y v) f = inl (aeval y f) + inr (filterInProof_3 y v f)) ∧
  ∀ (d : ℕ) (z β : Fin d → A), matrixInProof_74 (evalIdentity_3 z β) = evalIdentity_3 (matrixInProof_74 z) (polynomialUniv z β)

def NumberFieldCardCondition_14 : Prop := ∀ (F S σ : Type) [Field F] [Fintype S] [DecidableEq S] [Fintype σ] (w : AbsoluteValue F ℝ)
  (B : ℕ) (θ Λ : ℝ) (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S), lamInProof w B θ → card σ ^ card S ≤ B → 0 ≤ Λ →
  (∀ s, 0 ≤ M s) → (∀ α, w ((∏ s, ∑ p, C (evalIdentity_3 (a s) (b s) p) * X p).coeff α).snd ≤
    Λ * w ((∏ s, ∑ p, C (evalIdentity_3 (a s) (b s) p) * X p).coeff α).fst) →
  (∀ s p, w (a s p * T p) ≤ M s) → ∑ p, a s₀ p * T p = 0 →
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤ Λ * ∏ s, M s

def TopologicalSpaceCondition_2 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (B d : ℕ) (θ : ℝ) (z : Fin d → F)
  (s : Fin d → Fin d), lamInProof w B θ → d.factorial + 2 ≤ B → Function.Injective z → s ≠ id →
    ∃ a b, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b)))

def AbsoluteValueLamCondition : Prop := ∀ (F S P : Type) [Field F] [Fintype S] [Fintype P] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ)
  (c : S → P → F), lamInProof w B θ → card S + 2 ≤ B →
    ∃ t : P → ℕ, (∀ p, t p ≤ card S ^ 2) ∧ ∀ s p, θ ^ (3 * card S) * w (c s p) ≤ w (∑ r, t r * c s r)

def AbsoluteValueIsNonarchimedean_4 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (d : ℕ) (q : ℝ) (z β : Fin d → F),
  IsNonarchimedean w → 1 < q → (∀ n : ℕ, 0 < n → n ≤ d → w n = 1) → (∀ a, w (z a) ≤ 1) →
  (∀ i, w (polynomialUniv z β i) ≤ 1) → (∀ a b, w (β a - β b) ≤ q * w (z a - z b)) → ∀ a, w (β a) < q

def PolynomialSeparableCondition : Prop := ∀ (d : ℕ) (P : Polynomial ℚ) (v : Fin d → ℚ), P.Separable → ∃ R : Polynomial ℚ,
  ∀ (F : Type) [Field F] [CharZero F] (z : Fin d → F),
    P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
      (polynomialUniv z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F)

def IsIntegralMinpolyCondition : Prop := ∀ (x : ℂ) (d : ℕ), IsIntegral ℚ x → (minpoly ℚ x).natDegree = d →
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F), Function.Injective z ∧
    (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a))

variable (G : ℕ → ℕ)

def MvPolynomialBoundedDegreeCondition_29 : Prop := ∀ (g d k : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ), d + k ≤ g →
  Bounded g H → ∃ R : MvPolynomial τ ℤ, Bounded (G g) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = matrixInProof_74 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H

def MvPolynomialCardCondition_42 : Prop := ∀ (g d : ℕ) (σ : Type) [Fintype σ] (x : σ → MvPolynomial (Fin d) ℤ), d + card σ ≤ g →
  (∀ p, Bounded g (x p)) → ∃ f : (σ →₀ ℕ) → MvPolynomial (Fin d) ℤ, (∀ α, Bounded (G g) (f α)) ∧
    ∀ (A : Type) [CommRing A] (z : Fin d → A) (α : σ →₀ ℕ),
      aeval (matrixInProof_74 z) (f α) = (∏ s : Fin d → Fin d, ∑ p, C (aeval (z ∘ s) (x p)) * X p).coeff α

def AbsoluteValueMvPolynomialCondition_9 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F)
  (x : MvPolynomial (Fin d) ℤ) (r : F), d ≤ g → Bounded g x → lamInProof w (G g) θ → Function.Injective z → 0 ≤ Λ →
  (∀ f, Bounded (G g) f → w (filterInProof_3 (matrixInProof_74 z) (polynomialUniv z β) f) ≤ Λ * w (aeval (matrixInProof_74 z) f)) →
    w (r * aeval z x) ≤ 1 → θ ^ G g * w (r * filterInProof_3 z β x) ≤ Λ

def NumberFieldPolynomialCondition_28 : Prop := ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d), d ≤ g → Function.Injective z → (∀ b, IsIntegral ℤ (z b)) →
  ExplicitBounds.CycleTypeRingOfIntegersTheory.PrimeIsIntegralCondition m (τ (z a)) → (matrixInProof_74 z = fun i => (e i : F)) →
  ((polynomialUniv z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ f, Bounded (G g) f → PrimePadicNormCondition (m * (G g).factorial) e v f) →
    IsIntegral ℤ (((G g).factorial : F) * Polynomial.aeval (z a) R)

def LiftExplicitBoundsCondition_4 : Prop := MvPolynomialBoundedDegreeCondition → MvPolynomialBoundedDegreeCondition_16
def LiftExplicitBoundsCondition_3 : Prop := MvPolynomialBoundedDegreeCondition → MvPolynomialBoundedDegreeCondition_16 → ∀ G G', ClosedConditionDimCondition 1 G G' → MvPolynomialBoundedDegreeCondition_29 G'
def LiftExplicitBoundsCondition_2 : Prop := MvPolynomialBoundedDegreeCondition → ∀ G G', Lift G G' → MvPolynomialBoundedDegreeCondition_29 G → MvPolynomialCardCondition_42 G'
def LiftExplicitBoundsCondition : Prop := MvPolynomialBoundedDegreeCondition → MvPolynomialAevalCondition_31 → NumberFieldCardCondition_14 → TopologicalSpaceCondition_2 → AbsoluteValueLamCondition → ∀ G G', Lift G G' →
  MvPolynomialCardCondition_42 G → AbsoluteValueMvPolynomialCondition_9 G'
def ExplicitBoundsLiftCondition : Prop := MvPolynomialBoundedDegreeCondition → ExplicitBounds.PadicNormAbsoluteValueTheory.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4 → ExplicitBounds.CycleTypeRingOfIntegersTheory.NumberFieldPrimeCondition_13 → LamNormedFieldCondition → AbsoluteValueIsNonarchimedean_4 →
  ∀ G G', Lift G G' → AbsoluteValueMvPolynomialCondition_9 G → NumberFieldPolynomialCondition_28 G'
def LiftCondition_172 : Prop := MvPolynomialBoundedDegreeCondition → LamNormedFieldCondition → PolynomialSeparableCondition → IsIntegralMinpolyCondition → ∀ G G', Lift G G' →
  AbsoluteValueMvPolynomialCondition_9 G → NumberFieldPolynomialCondition_28 G → ExplicitBoundsFactorialCondition G'

structure BirationalData : Prop where
  powDvdIdeal : LamNormedFieldCondition
  roots : LiftExplicitBoundsCondition_4
  dual : MvPolynomialAevalCondition_31
  product : NumberFieldCardCondition_14
  separation : TopologicalSpaceCondition_2
  vector : AbsoluteValueLamCondition
  strict : AbsoluteValueIsNonarchimedean_4
  polynomialUniv : PolynomialSeparableCondition
  split : IsIntegralMinpolyCondition
  maps : LiftExplicitBoundsCondition_3
  ringHomIff : LiftExplicitBoundsCondition_2
  speed : LiftExplicitBoundsCondition
  integral : ExplicitBoundsLiftCondition
  normLePadicAlgCl : LiftCondition_172

end Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
