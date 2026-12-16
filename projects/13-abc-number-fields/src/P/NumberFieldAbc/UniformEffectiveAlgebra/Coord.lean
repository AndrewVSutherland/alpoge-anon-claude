import P.NumberFieldAbc.FixedDegreeInequality.Index2

noncomputable section
namespace Arithmetic.FixedDegree.SumAssocPolyTheory
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

abbrev ArithmeticFixedDegreeCarrier (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ ArithmeticFixedDegreeCarrier s r φ) ℤ

abbrev ArithmeticFixedDegreeCarrier_2 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def coordImpl (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def polyInProof (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def valuationIdentity_2 (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def polyInProof_3 (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def polyInProof_2 (P : ShapeKindData s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def polyInProof_6 : IterateClass s r φ (Poly γ s r φ) :=
  ⟨coordImpl, polyInProof, valuationIdentity_2, size, 0, 0, 0, polyInProof_3, 0⟩

def polyInProof_7 (P : ShapeKindData s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.fieldIdentity (polyInProof_6 (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def matrixMvPolynomial_7 (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (matrixDependent fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def polyInProof_4 (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) : ArithmeticFixedDegreeCarrier_2 s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim coordImpl <| Sum.elim valuationIdentity_2 <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => polyInProof_7 P j) <| Sum.elim (fun q => polyInProof_3 q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => matrixMvPolynomial_7 𝓛

def kindInProof (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def polynomialMvPolynomial_5 [Fintype φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, polyInProof_4 P 𝓛 i ^ kindInProof g

def basicOpenEqPresheaf [Fintype φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (g : ℕ) (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, polyInProof_4 P 𝓛 i ^ (kindInProof g - k i)

instance instDecidableEqInProof_2 [DecidableEq φ] : DecidableEq (ArithmeticFixedDegreeCarrier_2 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))

instance instDecidableEqInProof [DecidableEq φ] : DecidableEq (ArithmeticFixedDegreeCarrier s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

section ArithmeticCarrier_6
variable [DecidableEq φ]
def derivativeEqHahnSeries (i : ArithmeticFixedDegreeCarrier_2 s r φ) (n : ℕ) : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ := fun i' => if i' = i then n else 0
def inrInl_6 (a : Bool) : ArithmeticFixedDegreeCarrier_2 s r φ := .inr (.inl a)
def inrInl_17 : ArithmeticFixedDegreeCarrier_2 s r φ := .inr (.inr (.inl ()))
def inlInr_21 (l : Fin s ⊕ Fin r) : ArithmeticFixedDegreeCarrier_2 s r φ := .inl l
def inrInl_16 (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : ArithmeticFixedDegreeCarrier_2 s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end ArithmeticCarrier_6

section Values
variable [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (D W T e t g : ℕ)

def polyInProof_9 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  coordImpl l * valuationIdentity_2 (P.shape f).real ^ (-(P.shape f).e l).toNat
def polyInProof_11 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  valuationIdentity_2 (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def matrixPoly (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => valuationIdentity_2 (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.fieldIdentity (polyInProof_6 (γ := 𝓛.γ)) j l k
def matrixPoly_2 (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => polyInProof_3 j f (i, k)
def polyInProof_13 (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * polyInProof_2 P j f i * ∏ i', polyInProof_3 j f (i', i')
def polyInProof_10 (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, coordImpl l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
      polyInProof_3 j f (i, i)) ^ (T - 2 * P.y j - 1)
def polyInProof_8 (f : φ) : Poly 𝓛.γ s r φ :=
  coordImpl P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def inrInlShape_2 (j : Fin (s + 1)) (f : φ) : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ :=
  derivativeEqHahnSeries (inrInl_6 (P.shape f).real) 1 + ∑ i, derivativeEqHahnSeries (inrInl_16 j f i) 1
def inrInlShape (j : Fin (s + 1)) (f : φ) : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ :=
  derivativeEqHahnSeries (inrInl_6 (P.shape f).real) ((P.shape f).valuationEqOne_2 D W) +
    if (P.shape f).real then derivativeEqHahnSeries inrInl_17 (P.G j) else 0

def mvPolynomialBase (j : Fin (s + 1)) (f : φ) : LeadCarrier s r → Poly 𝓛.γ s r φ :=
  let fr := basicOpenEqPresheaf P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (valuationIdentity_2 κ.real)) fun l => fr (derivativeEqHahnSeries (inrInl_6 κ.real) (κ.e l).toNat)
      (polyInProof_9 P 𝓛 f l))
    (fun l => fr (derivativeEqHahnSeries (inlInr_21 l) 1 + derivativeEqHahnSeries (inrInl_6 κ.real) (-κ.e l).toNat)
        (polyInProof_11 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (polyInProof_2 P j f q.2)) fun l =>
        fr (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (polyInProof_3 j f q)

def polyInProof_12 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_8 P 𝓛 e t f)) fun j =>
    basicOpenEqPresheaf P 𝓛 g (inrInlShape P D W j f) (polyInProof_10 P 𝓛 D T j f)

open Classical in
def polynomialFractionRing (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (coordImpl l * polyInProof l a)

def subInProof_9 : MvPolynomialLenData 𝓛.γ (ArithmeticFixedDegreeCarrier s r φ) (LeadCarrier s r) φ (Option (Fin (s + 1)))
    (Fin r × Option (Fin s)) :=
  ⟨polynomialMvPolynomial_5 P 𝓛 g, fun o f => mvPolynomialBase P 𝓛 g (o.getD 0) f, fun o f =>
      polyInProof_12 P 𝓛 D W T e t g o f,
    polynomialFractionRing 𝓛⟩

def derivationCoord {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R) :
    IterateClass s r φ R :=
  let ev := derivationInProof_2 c x
  ⟨fun l => ev (coordImpl l), fun l k => ev (polyInProof l k), fun a => ev (valuationIdentity_2 a), fun a => ev (size a),
    fun f l => E * ev (mvPolynomialBase P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (mvPolynomialBase P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (mvPolynomialBase P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (polyInProof_3 j f q), fun o f => E * ev (polyInProof_12 P 𝓛 D W T e t g o f)⟩
end Values

def algHomLiftEquiv {F : Type} (z : IterateClass s r φ F) : ArithmeticFixedDegreeCarrier s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end Arithmetic.FixedDegree.SumAssocPolyTheory

end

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
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        Bounded ((g + 2) ^ 4) (polyInProof_3 (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, Bounded ((g + 2) ^ 4) (polyInProof_2 (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, Bounded ((g + 2) ^ 4) (polyInProof_9 P 𝓛 f l)) ∧
    (∀ f l, Bounded ((g + 2) ^ 4) (polyInProof_11 P 𝓛 f l)) ∧ ∀ f,
        Bounded ((g + 2) ^ 4) (polyInProof_8 P 𝓛 e t f)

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
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        Bounded ((g + 2) ^ 4) (polyInProof_3 (γ := 𝓛.γ) j f q)) →
    (∀ j f i, Bounded ((g + 2) ^ 4) (polyInProof_2 (γ := 𝓛.γ) P j f i)) →
    (∀ f l, Bounded ((g + 2) ^ 4) (polyInProof_9 P 𝓛 f l)) →
    (∀ f l, Bounded ((g + 2) ^ 4) (polyInProof_11 P 𝓛 f l)) →
        (∀ f, Bounded ((g + 2) ^ 4) (polyInProof_8 P 𝓛 e t f)) →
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
  [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
      CardCondition_19 D W T θ e t g P 𝓛 →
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
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
            z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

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
  [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
      CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.FieldIdentitySubmatrixCondition z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 → derivationInProof_2 c (algHomLiftEquiv z) (polynomialMvPolynomial_5 P 𝓛 g) ≠ 0

def CardConditionEvalCondition : Prop := ArithmeticFixedDegreeCondition_3 → DerivationPolyCondition → EvalDerivationCondition → CardConditionEvalCondition_2 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
  CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.SignIdentityWittVectorCondition z D W T e t →
      P.FieldIdentitySubmatrixCondition z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := derivationInProof_2 c (algHomLiftEquiv z); let δ := ev (polynomialMvPolynomial_5 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (mvPolynomialBase P 𝓛 g j f (.inl (.inl (.inl o)))) / δ =
          P.evalIdentity_2 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (mvPolynomialBase P 𝓛 g j f (.inl (.inl (.inr l)))) / δ =
          P.evalIdentity_2 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (mvPolynomialBase P 𝓛 g j f (.inl (.inr (none, i)))) / δ =
          P.evalIdentity_2 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (mvPolynomialBase P 𝓛 g j f (.inr o)) / δ = P.evalIdentity_2 z j f (.inr o)) ∧
      ∀ o, ev (polyInProof_12 P 𝓛 D W T e t g o f) / δ = z.β o f

def CardConditionEvalCondition_3 : Prop := ArithmeticFixedDegreeCondition_3 → DerivationPolyCondition → EvalDerivationCondition → CardConditionEvalCondition_2 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r),
  CardCondition_19 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F), P.SignIdentityWittVectorCondition z D W T e t →
      P.FieldIdentitySubmatrixCondition z (· ≠ 0) →
    eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := derivationInProof_2 c (algHomLiftEquiv z); let δ := ev (polynomialMvPolynomial_5 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (mvPolynomialBase P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

theorem cardCondition_15 (hcard : CardCondition_27) (hfb : MvPolynomialBoundedDegreeCondition_9)
    (hubImpl : CardConditionBoundedDegreeCondition) (hdb : CardConditionBoundedDegreeCondition_8) (hln : CardConditionBoundedDegreeCondition_4)
    (hcnImpl : CardConditionBoundedDegreeCondition_2) (hgn : CardConditionBoundedDegreeCondition_5) (depGt_2 : CardConditionBoundedDegreeCondition_7) (getDInProof_2 : BoundedDegreeValuationIdentity)
    (hfe : ArithmeticFixedDegreeCondition_3) (hfr : DerivationPolyCondition) (hje : EvalDerivationCondition) (hreImpl : DerivationCoordCondition)
    (hul : CardConditionDerivationCondition) (huf : CardConditionDerivationCondition_2) (hugImpl : CardConditionDerivationCondition_3)
    (hIdealGtElim : CardConditionBoundedDegreeCondition_3) (maxInProof_112 : CardConditionBoundedDegreeCondition_6) (hunImpl : CardConditionDerivationCondition_4) (hfp : IterateClassCondition)
    (hfd : CardConditionEvalCondition_2) (hfl : CardConditionEvalCondition) (hfc : CardConditionEvalCondition_3) : CardConditionLenConditionCondition_2 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have hsetImpl : CardCondition_19 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, hValuationIdentity⟩ := hdb hL hfb hubImpl s r D W T θ e t g φ P 𝓛 hsetImpl
  obtain ⟨-, -, hu, hvImpl, htriImpl, hradImpl, hloc, hinv, hend⟩ := hln hL s r D W T θ e t g φ P 𝓛 hsetImpl
  obtain ⟨hNormLeX, hSphereMembership⟩ := getDInProof_2 s r D W T θ e t g φ P 𝓛 hValuationIdentity hu hvImpl htriImpl hradImpl hloc hinv hend
    (hcnImpl hL s r D W T θ e t g φ P 𝓛 hsetImpl) (hgn hL s r D W T θ e t g φ P 𝓛 hsetImpl)
  refine ⟨ArithmeticFixedDegreeCarrier s r φ, inferInstance, subInProof_9 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => hNormLeX _ _ _, fun j f => hSphereMembership _ _, depGt_2 hL s r D W T θ e t g φ P 𝓛 hsetImpl⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 hsetImpl R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 hsetImpl R c x E hE
    have hCastLeIdentity_3 := hugImpl hfe s r D W T θ e t g φ P 𝓛 hsetImpl R c x E hE
    have hu' := hIdealGtElim hfe hfr hje s r D W T θ e t g φ P 𝓛 hsetImpl hValuationIdentity R c x E hE
    refine ⟨derivationCoord P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        hCastLeIdentity_3 f j⟩⟩⟩, hu'.1, hu'.2,
      maxInProof_112 hfe s r D W T θ e t g φ P 𝓛 hsetImpl hValuationIdentity hNormLeX R c x E hE,
      hunImpl hfe s r D W T θ e t g φ P 𝓛 hsetImpl R c x E hE,
      hreImpl s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU hJImpl hE
    have hδ := hfd hfr hje s r D W T θ e t g φ P 𝓛 hsetImpl F c z hU hJImpl
    have hLogGt := hfl hfe hfr hje hfd s r D W T θ e t g φ P 𝓛 hsetImpl F c z hF hU hJImpl
    have hcol := hfc hfe hfr hje hfd s r D W T θ e t g φ P 𝓛 hsetImpl F c z hF hU hJImpl
    refine ⟨algHomLiftEquiv z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(hLogGt (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (hreImpl s r φ F 𝓛 c (algHomLiftEquiv z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (hLogGt (j.getD 0) f).1 o
      · exact (hLogGt (j.getD 0) f).2.1 l
      · exact (hLogGt (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (hLogGt (j.getD 0) f).2.2.2.1 o
    · simp [coordImpl, algHomLiftEquiv, derivationInProof_2]
    · simp [polyInProof, algHomLiftEquiv, derivationInProof_2]

end Arithmetic.FixedDegree

end
