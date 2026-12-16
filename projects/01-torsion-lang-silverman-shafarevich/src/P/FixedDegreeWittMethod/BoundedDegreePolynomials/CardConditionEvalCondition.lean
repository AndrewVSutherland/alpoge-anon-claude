import P.FixedDegreeWittMethod.WittCoordinateIdeals.Coord

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)

def CardCondition_19 {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : ShapeKindData s r φ)
    (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) : Prop :=
  P.NumberFieldLogHeightCondition W T θ g ∧ 𝓛.CardNatAbsCondition g ∧ s + r + D + W + T + e + t + card φ ≤ g

def CardCondition_27 : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (ArithmeticFixedDegreeCarrier s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def MvPolynomialBoundedDegreeCondition_9 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), Bounded b a → (∀ i, Bounded B (F i)) →
    Bounded (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def CardConditionBoundedDegreeCondition : Prop := MvPolynomialBoundedDegreeCondition → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
    ∀ i, Bounded (3 * (g + 2) ^ 2) (polyInProof_4 P 𝓛 i)

def CardConditionBoundedDegreeCondition_8 : Prop := MvPolynomialBoundedDegreeCondition → MvPolynomialBoundedDegreeCondition_9 → CardConditionBoundedDegreeCondition →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
    CardCondition_19 D W T θ e t g P 𝓛 → Bounded ((g + 2) ^ 20) (polynomialMvPolynomial_5 P 𝓛 g) ∧
      ∀ k a, Bounded ((g + 2) ^ 4) a → Bounded ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a)

def CardConditionBoundedDegreeCondition_4 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, Bounded ((g + 2) ^ 4) (coordImpl (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), Bounded ((g + 2) ^ 4) (polyInProof (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, Bounded ((g + 2) ^ 4) (valuationIdentity_2 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, Bounded ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), Bounded ((g + 2) ^ 4) (polyInProof_3 (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, Bounded ((g + 2) ^ 4) (polyInProof_2 (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, Bounded ((g + 2) ^ 4) (polyInProof_9 P 𝓛 f l)) ∧
    (∀ f l, Bounded ((g + 2) ^ 4) (polyInProof_11 P 𝓛 f l)) ∧ ∀ f, Bounded ((g + 2) ^ 4) (polyInProof_8 P 𝓛 e t f)

def CardConditionBoundedDegreeCondition_2 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
    ∀ j f l i, Bounded ((g + 2) ^ 4) (polyInProof_13 P 𝓛 j f l i)

def CardConditionBoundedDegreeCondition_5 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
    ∀ j f, Bounded ((g + 2) ^ 4) (polyInProof_10 P 𝓛 D T j f)

def CardConditionBoundedDegreeCondition_7 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
    ∀ i, Bounded ((g + 2) ^ 20) (polynomialFractionRing (φ := φ) 𝓛 i)

def BoundedDegreeValuationIdentity : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
    (∀ k a, Bounded ((g + 2) ^ 4) a → Bounded ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a)) →
    (∀ a, Bounded ((g + 2) ^ 4) (valuationIdentity_2 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, Bounded ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), Bounded ((g + 2) ^ 4) (polyInProof_3 (γ := 𝓛.γ) j f q)) →
    (∀ j f i, Bounded ((g + 2) ^ 4) (polyInProof_2 (γ := 𝓛.γ) P j f i)) →
    (∀ f l, Bounded ((g + 2) ^ 4) (polyInProof_9 P 𝓛 f l)) →
    (∀ f l, Bounded ((g + 2) ^ 4) (polyInProof_11 P 𝓛 f l)) → (∀ f, Bounded ((g + 2) ^ 4) (polyInProof_8 P 𝓛 e t f)) →
    (∀ j f l i, Bounded ((g + 2) ^ 4) (polyInProof_13 P 𝓛 j f l i)) →
    (∀ j f, Bounded ((g + 2) ^ 4) (polyInProof_10 P 𝓛 D T j f)) →
    (∀ j f i, Bounded ((g + 2) ^ 20) (mvPolynomialBase P 𝓛 g j f i)) ∧
      ∀ o f, Bounded ((g + 2) ^ 20) (polyInProof_12 P 𝓛 D W T e t g o f)

def ArithmeticFixedDegreeCondition_3 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def DerivationPolyCondition : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : ShapeKindData s r φ) (c : γ → R)
  (x : ArithmeticFixedDegreeCarrier s r φ → R) (z : IterateClass s r φ R), (∀ l k, z.ν l k = derivationInProof_2 c x (polyInProof l k)) →
    (∀ j l k, derivationInProof_2 c x (P.fieldIdentity (polyInProof_6 (γ := γ)) j l k) = P.fieldIdentity z j l k) ∧
      ∀ j, derivationInProof_2 c x (polyInProof_7 (γ := γ) P j) = ((P.fieldIdentity z j).submatrix finSumFinEquiv.symm id).det

def EvalDerivationCondition : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)
  (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R),
    eval (fun l => derivationInProof_2 c x (coordImpl l)) (matrixDependent fun i => subst c (𝓛.ρ i)) =
      derivationInProof_2 c x (matrixMvPolynomial_7 (φ := φ) 𝓛)

def DerivationCoordCondition : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)
  (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (z : IterateClass s r φ R), (∀ l, z.x l = derivationInProof_2 c x (coordImpl l)) →
    (∀ l k, z.ν l k = derivationInProof_2 c x (polyInProof l k)) →
      ∀ i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) z i = derivationInProof_2 c x (polynomialFractionRing (φ := φ) 𝓛 i)

def CardConditionDerivationCondition : Prop := ArithmeticFixedDegreeCondition_3 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R),
    derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1 → let z := derivationCoord P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def CardConditionDerivationCondition_2 : Prop := ArithmeticFixedDegreeCondition_3 → DerivationPolyCondition → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R),
    derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1 → let z := derivationCoord P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.fieldIdentity z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def CardConditionDerivationCondition_3 : Prop := ArithmeticFixedDegreeCondition_3 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R),
    derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1 → let z := derivationCoord P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.valuationEqOne_2 D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def CardConditionBoundedDegreeCondition_3 : Prop := ArithmeticFixedDegreeCondition_3 → DerivationPolyCondition → EvalDerivationCondition → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
  CardCondition_19 D W T θ e t g P 𝓛 →
  (∀ k a, Bounded ((g + 2) ^ 4) a → Bounded ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R),
    derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * derivationInProof_2 c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := derivationCoord P 𝓛 D W T e t g c x E
    P.FieldIdentitySubmatrixCondition z q' ∧ q' (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)))

def CardConditionBoundedDegreeCondition_6 : Prop := ArithmeticFixedDegreeCondition_3 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
  (∀ k a, Bounded ((g + 2) ^ 4) a → Bounded ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a)) →
  (∀ j f i, Bounded ((g + 2) ^ 20) (mvPolynomialBase P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R),
    derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * derivationInProof_2 c x A
    P.EvalIdentityShapeCondition (derivationCoord P 𝓛 D W T e t g c x E) q

def CardConditionDerivationCondition_4 : Prop := ArithmeticFixedDegreeCondition_3 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R),
    derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1 → let z := derivationCoord P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * derivationInProof_2 c x (polyInProof_12 P 𝓛 D W T e t g j f) ∧
      ∀ i, P.evalIdentity_2 z j f i = E * derivationInProof_2 c x (mvPolynomialBase P 𝓛 g (j.getD 0) f i)

def IterateClassCondition : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : ShapeKindData s r φ) (z : IterateClass s r φ F)
  (q : F → Prop), P.EvalIdentityShapeCondition z q → ∀ l, q (algHomLiftEquiv z l)

def CardConditionEvalCondition_2 : Prop := DerivationPolyCondition → EvalDerivationCondition → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r), CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.FieldIdentitySubmatrixCondition z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 → derivationInProof_2 c (algHomLiftEquiv z) (polynomialMvPolynomial_5 P 𝓛 g) ≠ 0

def CardConditionEvalCondition : Prop := ArithmeticFixedDegreeCondition_3 → DerivationPolyCondition → EvalDerivationCondition → CardConditionEvalCondition_2 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
  CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.SignIdentityWittVectorCondition z D W T e t → P.FieldIdentitySubmatrixCondition z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := derivationInProof_2 c (algHomLiftEquiv z); let δ := ev (polynomialMvPolynomial_5 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (mvPolynomialBase P 𝓛 g j f (.inl (.inl (.inl o)))) / δ = P.evalIdentity_2 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (mvPolynomialBase P 𝓛 g j f (.inl (.inl (.inr l)))) / δ = P.evalIdentity_2 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (mvPolynomialBase P 𝓛 g j f (.inl (.inr (none, i)))) / δ = P.evalIdentity_2 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (mvPolynomialBase P 𝓛 g j f (.inr o)) / δ = P.evalIdentity_2 z j f (.inr o)) ∧
      ∀ o, ev (polyInProof_12 P 𝓛 D W T e t g o f) / δ = z.β o f

def CardConditionEvalCondition_3 : Prop := ArithmeticFixedDegreeCondition_3 → DerivationPolyCondition → EvalDerivationCondition → CardConditionEvalCondition_2 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
  CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.SignIdentityWittVectorCondition z D W T e t → P.FieldIdentitySubmatrixCondition z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := derivationInProof_2 c (algHomLiftEquiv z); let δ := ev (polynomialMvPolynomial_5 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (mvPolynomialBase P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end Arithmetic.FixedDegree
