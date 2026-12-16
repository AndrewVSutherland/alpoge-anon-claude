import P.TranscendenceValuations.MordellLangCurves.GeneralPosition
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.FramePlaceDimDimData
open MvPolynomial IntermediateField Matrix ValuationHeightToolkit
noncomputable section

variable {k ι τ Ω : Type} [Field k] [Fintype ι] [DecidableEq ι] [Field Ω] [Algebra k Ω]

structure EncPrimrecCondition (d : ℕ) (F : ι → MvPolynomial ι k) : Prop where
  two : 2 ≤ d
  hom : ∀ i, (F i).IsHomogeneous d
  hYEqZero : ∀ y : ι → k, (∀ i, eval y (F i) = 0) → y = 0
def matrixInProof_44 (F : ι → MvPolynomial ι k) (y : ι → k) : ι → k := fun i => eval y (F i)
def subalgebraInProof (k₀ : Subfield k) (P : MvPolynomial τ k) : Prop := ∀ α, P.coeff α ∈ k₀
def IsAlgebraicSubfieldCondition (k₀ : Subfield k) : Prop := ∀ c : k, IsAlgebraic k₀ c → c ∈ k₀
def CharZeroValuationSubringCondition_3 (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) : Prop := ∃ (g : Matrix ι ι k) (G : ι → MvPolynomial ι k),
  g.det ≠ 0 ∧ EncPrimrecCondition d G ∧ (∀ i, subalgebraInProof k₀ (G i)) ∧ ∀ y, matrixInProof_44 F (g *ᵥ y) = g *ᵥ matrixInProof_44 G y
def MvPolynomialAevalCondition (k₀ : Subfield k) (w : τ → Ω) : Prop := ∀ P Q : MvPolynomial τ k, aeval w P = 0 → aeval w Q ≠ 0 →
  ∃ a : τ → k, (∀ i, a i ∈ k₀) ∧ eval a P = 0 ∧ eval a Q ≠ 0
structure Lift (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) : Prop where
  ind : AlgebraicIndependent k x
  alg : ∀ a : Ω, IsAlgebraic (adjoin k (Set.range x)) a
  app : ∀ i, φ (x i) = aeval x (F i)
def DifferentiableOnIccCondition (k : Type) [Field k] [Algebra k Ω] (v : τ → Ω) (ψ : Ω → Ω) : Prop := ∀ i, ∃ (j : τ) (c : k), ψ (v i) = c • v j

def IsAlgClosedMvPolynomialCondition_2 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [Fintype ι] (d : ℕ) (F : ι → MvPolynomial ι k), EncPrimrecCondition d F →
  ∀ q : MvPolynomial ι k, q ≠ 0 → ∃ y a b, b < a ∧ (matrixInProof_44 F)^[a] y = (matrixInProof_44 F)^[b] y ∧ eval y q ≠ 0
def IsAlgClosedCharZeroCondition_4 : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  IsAlgebraicSubfieldCondition k₀ → EncPrimrecCondition d F → Lift F x φ → (∀ r ∈ totalDegreeEqAeval x, IsAlgebraic (adjoin k (Set.range v)) r) → MvPolynomialAevalCondition k₀ (Sum.elim v (φ ∘ v)) →
  CharZeroValuationSubringCondition_3 k₀ d F
def EncArrCondition : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  IsAlgebraicSubfieldCondition k₀ → EncPrimrecCondition d F → Lift F x φ → (∀ r ∈ totalDegreeEqAeval x, IsAlgebraic (adjoin k (Set.range v)) r) → MvPolynomialAevalCondition k₀ v → DifferentiableOnIccCondition k v φ →
  algebraicIndependentEqZero k (Set.range v) ≤ 2 → (∃ s : Fin 3 → τ, (∀ i, v (s i) ≠ 0) ∧ ∀ (n : Fin 3 → ℤ) (c : k),
    ∏ i, v (s i) ^ n i = algebraMap k Ω c → n = 0) →
  CharZeroValuationSubringCondition_3 k₀ d F ∨ ∃ u ∈ adjoin k (Set.range v), Transcendental k u ∧ IsAlgebraic k⟮u⟯ (φ u) ∧ ∀ (ψ : Ω ≃+* Ω) (matrixInProof_953 : k ≃+* k),
    (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (matrixInProof_953 c)) → DifferentiableOnIccCondition k v ψ → IsAlgebraic k⟮u⟯ (ψ u)
def AnalyticOnNhdMapsToCondition : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] (k₀ : Subfield k) (q : MvPolynomial ι k),
  IsAlgebraicSubfieldCondition k₀ → Prime q → ((∃ r, r ≠ 0 ∧ subalgebraInProof k₀ r ∧ q ∣ r) ∨ ∃ d F, EncPrimrecCondition d F ∧ (∀ i, subalgebraInProof k₀ (F i)) ∧ q ∣ bind₁ F q) →
  ∃ c : k, c ≠ 0 ∧ subalgebraInProof k₀ (c • q)
def PolynomialDifferentiableCondition : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] (k₀ : Subfield k)
  (d e l : ℕ) (F G : ι → MvPolynomial ι k), IsAlgebraicSubfieldCondition k₀ → EncPrimrecCondition d F → 0 < l → matrixInProof_44 G = (matrixInProof_44 F)^[l] → CharZeroValuationSubringCondition_3 k₀ e G → CharZeroValuationSubringCondition_3 k₀ d F

end
end ProjectiveDynamics.FramePlaceDimDimData
