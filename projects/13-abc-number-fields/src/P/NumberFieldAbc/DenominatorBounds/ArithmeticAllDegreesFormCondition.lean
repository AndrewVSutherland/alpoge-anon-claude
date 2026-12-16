import P.NumberFieldAbc.HasseDerivatives.HasseDerivPsum
import P.NumberFieldAbc.DenominatorBounds.PrimeWittVectorCondition
import P.NumberFieldAbc.DenominatorBounds.PolynomialMvPolynomialCondition
import P.NumberFieldAbc.DenominatorBounds.Dominates
import P.NumberFieldAbc.DenominatorBounds.Model
import P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldFinrank
import P.NumberFieldAbc.DenominatorBounds.Bottom

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open MvPolynomial NumberField Module Height Arithmetic.V modularFormCard
open AbcStatement (ht)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.V.FinitePlaceCoreTheory (FrameTopSideSideData PrimeWittVectorCondition_4)
open Arithmetic.V.CharZeroCondition (FramesImpl evalIff AevalElimCondition_2 CharZeroAlgebraicIndependent_2 DominatesImpl)

def logFinrank (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (1 + Real.log (finrank ℚ F)) ^ B + cfInProof F

def NumberFieldFinitePlaceCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ varLocalHeight u ≤
      3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * cfInProof_2 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def NumberFieldInfinitePlaceCondition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ),
    (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * cfInProof_2 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def MatrixDetNumberFieldCondition : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ,
          ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → logFinrank B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β)))
            (fun β i => z.val (ξ β i)) a b →
        MvPolynomialAevalCondition_2 e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : AbcStatement.Pair} (𝒰 : FramesImpl P)
end Descent

def NumberFieldLogFinrankCondition : Prop := ∀ (F : Type) [Field F] [NumberField F], logFinrank 1 F = cfInProof_2 F ∧
  ∀ B : ℕ, 1 ≤ logFinrank B F ∧ sizeMvPolynomial B F = B * logFinrank B F ∧ ∀ B', B ≤ B' → logFinrank B F ≤
      logFinrank B' F
def SideCondition : Prop := NumberFieldFractionalIdealCondition_2 → NumberFieldFinitePlaceCondition_2
def TaylorExpansionCondition_2 : Prop := NumberFieldFractionalIdealCondition → NumberFieldInfinitePlaceCondition_13

end Arithmetic.AllDegreesForm.UniformVojtaSteps

end

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (specialize SubmoduleDenCondition MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5)

structure NumberFieldDenMvPolynomialMonData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  logInProof : logFinrank B F ≤ ρ * J
  small : ∀ g, varLocalHeight (c g) ≤ ρ * J
  size : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : derivationInProof_2 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, derivationInProof_2 c (z ∘ .inl) den * z (.inr l) = derivationInProof_2 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ normFinrank M ≤ k * J

def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialMonData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
      aevalIdentityInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmoduleDenCondition p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def NumberFieldCondition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 →
    2 * cfInProof_2 F ≤ X →
  ∃ a : 𝓞 F, varLocalHeight a ≤ X + 1 ∧ X - 1 ≤ normFinrank (1 + a * g)

def NumberFieldTraceCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ varLocalHeight δ ≤
    3 * cfInProof_2 F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

abbrev ArithmeticCarrier_2 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def mvPolynomialInProof_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (ArithmeticCarrier_2 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))

def inrInl_5 {α β μ : Type} (u : α) : ℕ → ArithmeticCarrier_2 α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)

def arithmeticAllDegreesForm_11 (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G

def NumberFieldInfinitePlaceCondition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F)
    (ν : ℝ),
  ∑ i, ht (z i) + 2 * cfInProof_2 F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ varLocalHeight (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ varLocalHeight (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * cfInProof_2 F)

def NumberFieldCardCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, varLocalHeight (y f) ≤ (Fintype.card φ + 2) * cfInProof_2 F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def NumberFieldUnivCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ varLocalHeight M ≤ 4 * cfInProof_2 F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), varLocalHeight a ≤ ∑ f,
        ht (x f) + (Fintype.card φ + 5) * cfInProof_2 F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def NumberFieldFinrankCondition_10 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfInProof_2 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤
          N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * cfInProof_2 F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infinitePlaceMult_2 β a b / finrank ℚ F ≤ normFinrank U + N * cfInProof_2 F

def ProConditionBirationalDataCondition : Prop := NumberFieldFractionalIdealCondition_2 → NumberFieldCondition_5
def ProCondition_4 : Prop := NumberFieldFractionalIdealCondition → NumberFieldTraceCondition_2
def ArithmeticAllDegreesFormCondition_61 : Prop := NumberFieldFractionalIdealCondition → NumberFieldInfinitePlaceCondition_5
def ArithmeticAllDegreesFormCondition_70 : Prop := NumberFieldFractionalIdealCondition_2 → NumberFieldCardCondition_10
def ArithmeticAllDegreesFormCondition_76 : Prop := NumberFieldFractionalIdealCondition_2 → NumberFieldFractionalIdealCondition → NumberFieldUnivCondition

end Arithmetic.AllDegreesForm.UniformVojtaSteps

end
