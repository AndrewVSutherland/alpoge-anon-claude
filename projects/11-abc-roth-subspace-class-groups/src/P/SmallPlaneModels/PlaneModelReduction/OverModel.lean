import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraicNumbers
import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldFinrankCondition

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

structure MvPolynomialPolynomialConstBallData (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] where
  t : Ω
  transcendental : Transcendental AlgebraicNumbers t
  finite : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω
  d : Derivation AlgebraicNumbers Ω Ω
  hOneIdentity_4 : d t = 1

namespace MvPolynomialPolynomialConstBallData
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω)

def transcendentalEqFinrank : ℕ := finrank AlgebraicNumbers⟮C.t⟯ Ω
def Over (v : Place Ω) (b : AlgebraicNumbers) (e : ℕ) : Prop :=
  0 < e ∧ v.1 (C.t - algebraMap AlgebraicNumbers Ω b) = exp (-e : ℤ)
def PlaceExpCondition : Prop := ∀ v : Place Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def ReducedHasDerivAtCondition (s : Ω) : Prop := IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) s ∧ AlgebraicNumbers⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def aevalElim (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end MvPolynomialPolynomialConstBallData

section Model
variable {K : Type} [Field K] [NumberField K]

def SizedImpl (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def valueImpl {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure ModelInProof (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  normIdentity_2 : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : SizedImpl g (2 * δ ^ 3) Λ ∧ SizedImpl B (2 * δ ^ 3) Λ ∧ SizedImpl (C Δ) (2 * δ ^ 3) Λ ∧
      SizedImpl (C R) (2 * δ ^ 3) Λ

def ModelInProof.FilterCondition {δ : ℕ} {Λ : ℝ} (M : ModelInProof K δ Λ) (i : K →+* AlgebraicNumbers) {Ω : Type} [Field Ω]
    [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω)
    (y : Ω) : Prop :=
  valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) C.t y M.g = 0 ∧ AlgebraicNumbers⟮C.t, y⟯ = ⊤ ∧ C.transcendentalEqFinrank = M.g.natDegree
end Model

def AlgebraicNumbersPlaceCondition_2 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω),
  (∀ v : Place Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.transcendentalEqFinrank) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.transcendentalEqFinrank) ∧
  ∀ w : Ω, (∀ v : Place Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) w

def AlgebraicNumbersPlaceCondition : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (v : Place Ω)
    (b : AlgebraicNumbers) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1
      (e * (C.t - algebraMap AlgebraicNumbers Ω b) * C.d w - j * w) < v.1 w

def AlgebraicNumbersPlaceCondition_3 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (v : Place Ω) (b : AlgebraicNumbers)
    (e N M : ℕ)
  (R : AlgebraicNumbers[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.aevalElim (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.aevalElim (aeval C.t R) N M w) = v.1 w)
def OverCondition_3 : Prop := AlgebraicNumbersPlaceCondition → AlgebraicNumbersPlaceCondition_3

def NumberFieldFinitePlaceCondition_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : ModelInProof K δ Λ)
    (i : K →+* AlgebraicNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (y : Ω) (v : Place Ω) (b : AlgebraicNumbers) (e : ℕ),
      M.FilterCondition i C y →
    C.Over v b e → 2 ≤ e → valueImpl i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
          (.C M.Δ)) = exp (-1 : ℤ)

def AlgebraicNumbersGenusCondition : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (g : ℕ) (s : Ω)
    (S : Finset AlgebraicNumbers), 2 ≤ g →
  Genus Ω g → C.PlaceExpCondition → C.ReducedHasDerivAtCondition s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.transcendentalEqFinrank ∧ ∃ l ≤ S.card * C.transcendentalEqFinrank, ∀ A B : AlgebraicNumbers[X], B ≠ 0 →
      (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
          2 * C.transcendentalEqFinrank < B.natDegree

def NumberFieldAlgebraicNumbersCondition_5 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω]
    [Algebra AlgebraicNumbers Ω]
  (C : MvPolynomialPolynomialConstBallData Ω) (s : Ω) (a l : ℕ) (G : (subringInProof_4 K)[X]), 1 ≤ a → 2 ≤ C.transcendentalEqFinrank → SubfieldWittVectorCondition a C.transcendentalEqFinrank G →
      AlgebraicNumbers⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : AlgebraicNumbers[X], B ≠ 0 → (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B =
        aeval C.t A →
      2 * C.transcendentalEqFinrank < B.natDegree) →
    DataImpl a C.transcendentalEqFinrank G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def NormedAddCommGroupInnerProduct_3 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∃ (M : ModelInProof K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω)
        (_ : Algebra AlgebraicNumbers Ω) (C : MvPolynomialPolynomialConstBallData Ω)
      (y : Ω) (g : ℕ), M.FilterCondition i C y ∧ C.PlaceExpCondition ∧ 2 ≤ g ∧ Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, valueImpl (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t₀)

def NumberFieldModelCondition_3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : ModelInProof K δ Λ)
    (i : K →+* AlgebraicNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.FilterCondition i C y →
    SizedImpl A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], SizedImpl A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
      C.aevalElim (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) =
          ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def NumberFieldModelCondition_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : ModelInProof K δ Λ)
    (i : K →+* AlgebraicNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (y : Ω), M.FilterCondition i C y →
    ∃ A : (𝓞 K)[X][X], SizedImpl A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
      C.ReducedHasDerivAtCondition (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def OverCondition : Prop := AlgebraicNumbersPlaceCondition_2 → AlgebraicNumbersPlaceCondition → AlgebraicNumbersPlaceCondition_3 → NumberFieldFinitePlaceCondition_2 → NumberFieldModelCondition_3 →
    NumberFieldModelCondition_2

def NumberFieldModelCondition : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ)
    (M : ModelInProof K δ Λ)
  (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (y : Ω) (A : (𝓞 K)[X][X]),
      M.FilterCondition i C y →
    SizedImpl A m L → n ≤ m →
    let ev := valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (subringInProof_4 K)[X], SubfieldWittVectorCondition (2 * δ * m) C.transcendentalEqFinrank G ∧ supportCoeff_3 G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t])
          (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, valueImpl (RingHom.id K) t₀ y₀ M.g = 0 →
        AbcStatement.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def NumberFieldAlgebraicNumbersCondition_15 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (subringInProof_4 K)[X]) (α β : K) (lam : subringInProof_4 K), DataImpl (28 * δ ^ 9) N G' α β lam ∧
      supportCoeff_3 G' + AbcStatement.ht α + AbcStatement.ht β + hP lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤
          (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t)
def ExplicitConstantsFormCondition_2 : Prop :=
  NormedAddCommGroupInnerProduct_3 → NumberFieldFinitePlaceCondition_2 → NumberFieldModelCondition_2 → NumberFieldModelCondition → AlgebraicNumbersGenusCondition → NumberFieldAlgebraicNumbersCondition_5 → NumberFieldAlgebraicNumbersCondition_15

end ExplicitBounds.PlaneModelReduction
