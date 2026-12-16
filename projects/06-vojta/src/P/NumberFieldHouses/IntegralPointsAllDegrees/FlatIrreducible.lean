import P.NumberFieldHouses.PlaneModels.OverModel
import P.NumberFieldHouses.IntegralPointsAllDegrees.Type
import P.NumberFieldHouses.IntegralPointsAllDegrees.EtaleCoordinates
import P.NumberFieldHouses.HomogeneousProjections.MapRingHomWittVector

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial IntermediateField Module PlaneModel D

def inrIdentitySubmodule {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : Prop := ∀ j, A.coeff j ≠ 0 → (A.coeff j).natDegree + j ≤ e

def PrimeWittVectorCondition (G : MvPolynomial (Fin 2) AlgebraicNumbers) {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω) : Prop :=
  Irreducible G ∧ Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ MvPolynomial.aeval ![x, y] G = 0

def NumberFieldAlgebraicNumbersCondition_6 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    PrimeWittVectorCondition (MvPolynomial.map i G) x y →
    ∃ (M : ModelInProof K δ ((δ * finrank ℚ K + 2) ^ 20 * (H + 1))) (C : MvPolynomialPolynomialConstBallData Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ (δ * finrank ℚ K + 2) ^ 20 * (H + 1) ∧ C.t = x - κ * y ∧
      M.FilterCondition i C (algebraMap AlgebraicNumbers Ω (i a₀) * y) ∧ inrIdentitySubmodule M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → valueImpl (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def AlgebraicNumbersGenusCondition : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (g n : ℕ) (s : Ω) (S : Finset AlgebraicNumbers),
  Genus Ω g → {v : Place Ω | 1 < v.1 C.t}.encard = n → 2 < 2 * g + n → C.ReducedHasDerivAtCondition s →
  (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.transcendentalEqFinrank ∧ ∃ l ≤ S.card * C.transcendentalEqFinrank, ∀ A B : AlgebraicNumbers[X], B ≠ 0 →
      (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → C.transcendentalEqFinrank < B.natDegree

def NumberFieldAlgebraicNumbersCondition_5 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]
  (C : MvPolynomialPolynomialConstBallData Ω) (s : Ω) (a l : ℕ) (G : (subringInProof_4 K)[X]), 1 ≤ a → 2 ≤ C.transcendentalEqFinrank → SubfieldWittVectorCondition a C.transcendentalEqFinrank G → AlgebraicNumbers⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : AlgebraicNumbers[X], B ≠ 0 → (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.transcendentalEqFinrank < B.natDegree) →
    DataImpl a C.transcendentalEqFinrank l (aevalNeZero G) ∧ Irreducible ((aevalNeZero G).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ∧
      matrixInProof_188 (aevalNeZero G) ≤ supportCoeff_3 G ∧ ∀ t₀ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = aevalIdentity_25 (aevalNeZero G) t₀ s₀

def SiegelCondition_2 : Prop :=
  NumberFieldFinitePlaceCondition_2 → NumberFieldModelCondition_2 → NumberFieldModelCondition → NumberFieldAlgebraicNumbersCondition_6 → AlgebraicNumbersGenusCondition → NumberFieldAlgebraicNumbersCondition_5 → PolyIsHomogeneousCondition → SiegelImpl

def MvPolynomialSizedCondition_4 : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), SizedImpl f δ H →
  Type' (MvPolynomial.map (Int.castRingHom AlgebraicNumbers) f) g n → 2 < 2 * g + n → ∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 →
    ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))
def SiegelCondition_3 : Prop := SiegelImpl → MvPolynomialSizedCondition_4

def MvPolynomialAlgebraicNumbers_5 : Prop := ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers,
  (Irreducible G → (∃ a b : AlgebraicNumbers, a ≠ 0 ∧ G = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨ ∃ g n, Type' G g n) ∧
  ∀ g n, Type' G g n → 1 ≤ n

def top {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (e + 1), monomial j ((A.coeff j).coeff (e - j))
def val {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (t y : Ω) (A : AlgebraicNumbers[X][X]) : Ω :=
  A.eval₂ (eval₂RingHom (algebraMap AlgebraicNumbers Ω) t) y
def Flat {δ : ℕ} {Λ : ℝ} (M : ModelInProof ℚ δ Λ) : Prop := inrIdentitySubmodule M.g M.g.natDegree ∧
  ((top M.g M.g.natDegree).map ((algebraMap ℚ AlgebraicNumbers).comp (algebraMap (𝓞 ℚ) ℚ))).Separable
def InfinitePlaceExpCondition {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (o : Place Ω) (u : Ω) : Prop :=
  o.1 u = WithZero.exp (1 : ℤ) ∧ ∀ v : Place Ω, v ≠ o → v.1 u ≤ 1

def ModelAlgebraicNumbersCondition_3 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ModelInProof ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (y : Ω),
  M.FilterCondition (algebraMap ℚ AlgebraicNumbers) C y → inrIdentitySubmodule M.g M.g.natDegree →
    ∃ (M' : ModelInProof ℚ δ ((δ + 2) ^ 20 * (Λ + 1))) (C' : MvPolynomialPolynomialConstBallData Ω) (b : ℕ), b ≤ 2 * δ ^ 3 ∧ C'.t = (C.t - b)⁻¹ ∧
      M'.FilterCondition (algebraMap ℚ AlgebraicNumbers) C' (y * C'.t) ∧ Flat M'

def ValuationIdentityElimCondition : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ModelInProof ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (y : Ω),
  M.FilterCondition (algebraMap ℚ AlgebraicNumbers) C y → ∃ (r n : ℕ) (A : Fin r → (𝓞 ℚ)[X][X]), r ≤ (δ + 2) ^ 6 ∧ n ≤ (δ + 2) ^ 12 ∧
    let ev := valueImpl ((algebraMap AlgebraicNumbers Ω).comp (algebraMap ℚ AlgebraicNumbers)) C.t y
    (∀ ν, PlaneModel.SizedImpl (A ν) ((δ + 2) ^ 20) ((δ + 2) ^ 30 * (Λ + 1)) ∧
      IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) (ev (A ν) / ev (.C M.Δ) ^ n)) ∧
    ∀ w : Ω, IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) w →
      ∃ (α : AlgebraicNumbers[X][X]) (c : Fin r → AlgebraicNumbers), w = val C.t y α + ∑ ν, c ν • (ev (A ν) / ev (.C M.Δ) ^ n)
def ArithmeticIntegralPointsCondition_8 : Prop := AlgebraicNumbersPlaceCondition_2 → AlgebraicNumbersPlaceCondition → AlgebraicNumbersPlaceCondition_3 → NumberFieldFinitePlaceCondition_2 → NumberFieldModelCondition_3 → ValuationIdentityElimCondition

def TranscendentalFiniteDimensional_2 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ModelInProof ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (y : Ω),
  M.FilterCondition (algebraMap ℚ AlgebraicNumbers) C y → Flat M → C.PlaceExpCondition ∧ (∀ v : Place Ω, v.1 y ≤ max 1 (v.1 C.t)) ∧
    ∃ θ : Place Ω → AlgebraicNumbers, Set.BijOn θ {v | 1 < v.1 C.t}
        {η | ((top M.g M.g.natDegree).map ((algebraMap ℚ AlgebraicNumbers).comp (algebraMap (𝓞 ℚ) ℚ))).eval η = 0} ∧
      ∀ (A : AlgebraicNumbers[X][X]) (e : ℕ), A.natDegree < M.g.natDegree →
        (inrIdentitySubmodule A e ↔ ∀ v : Place Ω, 1 < v.1 C.t → v.1 (val C.t y A) ≤ WithZero.exp (e : ℤ)) ∧
        (inrIdentitySubmodule A e → ∀ v : Place Ω, 1 < v.1 C.t →
          (v.1 (val C.t y A) < WithZero.exp (e : ℤ) ↔ (top A e).eval (θ v) = 0))

def AlgebraicNumbersPlaceCondition_4 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (o : Place Ω),
  (Genus Ω 0 → ∃ u, InfinitePlaceExpCondition o u) ∧ ∀ u, InfinitePlaceExpCondition o u → AlgebraicNumbers⟮u⟯ = ⊤ ∧
    ∃ Q : AlgebraicNumbers[X], Q ≠ 0 ∧ Q.natDegree ≤ C.transcendentalEqFinrank ∧ ∀ φ : Ω, (∀ v : Place Ω, v.1 φ ≤ max 1 (v.1 C.t)) →
      ∃ A : AlgebraicNumbers[X], A.natDegree ≤ C.transcendentalEqFinrank ∧ φ * aeval u Q = aeval u A

def ModelAlgebraicNumbersCondition_2 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ModelInProof ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω)
  (y : Ω), M.FilterCondition (algebraMap ℚ AlgebraicNumbers) C y → Flat M → Genus Ω 0 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgebraicNumbers) (A : (𝓞 E)[X][X]) (n : ℕ) (o : Place Ω),
      n ≤ (δ + 2) ^ 12 ∧ PlaneModel.SizedImpl A ((δ + 2) ^ 40) ((δ + 2) ^ 100 * (Λ + 1)) ∧
      InfinitePlaceExpCondition o (valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) C.t y A /
        valueImpl ((algebraMap AlgebraicNumbers Ω).comp (algebraMap ℚ AlgebraicNumbers)) C.t y (.C M.Δ) ^ n)
def ArithmeticIntegralPointsCondition_3 : Prop := AlgebraicNumbersPlaceCondition_2 → ValuationIdentityElimCondition → TranscendentalFiniteDimensional_2 → AlgebraicNumbersPlaceCondition_4 → MatrixMvPolynomialCondition_2 → ModelAlgebraicNumbersCondition_2

def IsIntegralAdjoinCondition {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω) (δ : ℕ) (L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgebraicNumbers) (A B Q : E[X]) (u : Ω), AlgebraicNumbers⟮u⟯ = ⊤ ∧ Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, AbcStatement.ht (P.coeff k) ≤ L) ∧
    x * aeval u (Q.map i) = aeval u (A.map i) ∧ y * aeval u (Q.map i) = aeval u (B.map i)

def ModelAlgebraicNumbersCondition_4 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ModelInProof ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω)
  (y : Ω), M.FilterCondition (algebraMap ℚ AlgebraicNumbers) C y → Flat M → Genus Ω 0 → IsIntegralAdjoinCondition C.t y δ ((δ + 2) ^ 150 * (Λ + 1))
def ArithmeticIntegralPointsCondition_6 : Prop := ModelAlgebraicNumbersCondition_2 → TranscendentalFiniteDimensional_2 → AlgebraicNumbersPlaceCondition_4 → MatrixMvPolynomialCondition_2 → ModelAlgebraicNumbersCondition_4

def MvPolynomialAlgebraicNumbers_4 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω),
  SizedImpl f δ H → PrimeWittVectorCondition (MvPolynomial.map (Int.castRingHom AlgebraicNumbers) f) x y → Genus Ω 0 →
    IsIntegralAdjoinCondition x y δ ((δ + 2) ^ 200 * (H + 1))
def RegularCondition_4 : Prop := NumberFieldAlgebraicNumbersCondition_6 → ModelAlgebraicNumbersCondition_3 → ModelAlgebraicNumbersCondition_4 → MvPolynomialAlgebraicNumbers_4

end Arithmetic.IntegralPoints
