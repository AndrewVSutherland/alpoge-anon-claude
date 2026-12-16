import P.FixedDegreeWittMethod.WittCoordinateIdeals.AbcRelativeFixedDegreeCondition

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
  (∏ l, coordImpl l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, polyInProof_3 j f (i, i)) ^ (T - 2 * P.y j - 1)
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
    (fun l => fr (derivativeEqHahnSeries (inlInr_21 l) 1 + derivativeEqHahnSeries (inrInl_6 κ.real) (-κ.e l).toNat) (polyInProof_11 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (polyInProof_2 P j f q.2)) fun l => fr (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (polyInProof_3 j f q)

def polyInProof_12 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_8 P 𝓛 e t f)) fun j =>
    basicOpenEqPresheaf P 𝓛 g (inrInlShape P D W j f) (polyInProof_10 P 𝓛 D T j f)

open Classical in
def polynomialFractionRing (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (coordImpl l * polyInProof l a)

def subInProof_9 : MvPolynomialLenData 𝓛.γ (ArithmeticFixedDegreeCarrier s r φ) (LeadCarrier s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) :=
  ⟨polynomialMvPolynomial_5 P 𝓛 g, fun o f => mvPolynomialBase P 𝓛 g (o.getD 0) f, fun o f => polyInProof_12 P 𝓛 D W T e t g o f,
    polynomialFractionRing 𝓛⟩

def derivationCoord {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R) : IterateClass s r φ R :=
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
