import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.SiegelThetaBounds.ThetaMapImages.EmptyISupNonneg
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.IdealMvPolynomialCondition_6
open Matrix Complex MvPolynomial PureShimura PureShimura.H PureShimura.Dt NumberField
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 submoduleInProof_10 MonicNatDegreeCondition_2)
open SiegelModularVarieties.GaloisOrbitLemmas (IsAlgebraicValuationCondition)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelOptimalBounds (E)
open PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory (subalgebraInProof_8)

def subringInProof_5 {σ L : Type} [Field L] (T : σ → L) (a : L) (X : ℕ) : Prop := ∃ p, MonicNatDegreeCondition_2 p X ∧ p.eval₂ (mvPolynomialInProof_8 T) a = 0
def ContainsSpecialLinearCharZero : Prop := ∀ j R, ContainsSpecialLinearImpl R → R + 2 * j ≤ E 1 R → E j R ≤ A 3 R
def SubringComapIdentityCondition : Prop := ∀ (σ τ L : Type) [Fintype σ] [Fintype τ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w : τ → L) a (X ν : ℕ),
  ContainsSpecialLinearImpl X → Fintype.card τ ≤ X → 0 < ν → ν ≤ X → (∀ i, subringInProof_5 T (ν * w i) X) → subringInProof_5 w a X → subringInProof_5 T (ν ^ SiegelModularVarieties.IntegralClosureBounds.hMap_9.rtImpl X * a) (E 1 X)
def PtsTailGtCondition : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (X : ℕ), ContainsSpecialLinearImpl X →
  (∀ (q : Polynomial (MvPolynomial σ ℤ)) a, q.natDegree ≤ X → (∀ k, submoduleInProof_10 (q.coeff k) X (2 ^ X)) → q.eval₂ (mvPolynomialInProof_8 T) a = 0 →
    subringInProof_5 T (mvPolynomialInProof_8 T q.leadingCoeff * a) (E 1 X)) ∧
  ∀ s : Finset L, s.card ≤ X → (∀ a ∈ s, subringInProof_5 T a X) → (∃ p, MonicNatDegreeCondition_2 p (E 1 X) ∧ ∀ a ∈ s, p.eval₂ (mvPolynomialInProof_8 T) a = 0) ∧
    ∃ F, F ≠ 0 ∧ submoduleInProof_10 F (E 1 X) (2 ^ E 1 X) ∧ ∀ a ∈ s, subringInProof_5 T (mvPolynomialInProof_8 T F / a) (E 2 X)
structure FilterExpCondition_3 {κ : Type} (s : κ → ℂ) (G : subalgebraInProof_8 κ) (pt : subringInProof_12 G.x →+* ℂ) (X Z : ℕ) : Prop where
  le : G.n ≤ X ∧ G.M ≤ X
  int : ∀ i, subringInProof_5 G.x (G.M * G.ξ i) X
  mNePolynomial : ∀ j, subringInProof_5 G.ξ (G.x j) X
  ev : ∀ i, val pt (G.ξ i) = s i
  completionIdentity : ∀ a, subringInProof_5 G.x a Z → val pt a = 0 → a = 0
  rel : ∀ f : MvPolynomial κ ℤ, submoduleInProof_10 f X (2 ^ X) → aeval s f = 0 → aeval G.ξ f = 0
  alg : ∀ P : MvPolynomial κ ℂ, matrixInProof_9 X P → eval s P = 0 → eval (fun i => G.j (G.ξ i)) P = 0
def OrderIntermediateFieldCondition : Prop := ∀ (κ : Type) [Fintype κ] (s : κ → ℂ) (k R : ℕ), ContainsSpecialLinearImpl R → Fintype.card κ ≤ R →
  ∃ G pt X, R ≤ X ∧ X ≤ E ((k + R + 9) * (R + 1)) R ∧ G.n ≤ R ∧ FilterExpCondition_3 s G pt X (E k X)
def CharZeroIsAlgClosedCondition_44 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K) (X Y : ℕ), ContainsSpecialLinearImpl X → n ≤ X →
  E (20 * n + 20) X ≤ Y → AlgebraicIndependent ℚ x → Φ.card ≤ X → (∀ φ ∈ Φ, φ ≠ 0 ∧ subringInProof_5 x φ X) → ∃ (Ψ : Finset K) (N e : ℕ),
    Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧ N ≤ Y ∧ e ≤ Y ∧ Ψ.card ≤ Y ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ subringInProof_5 x ψ Y) ∧
      ∀ a, ∃ t : Fin n → K, DepCondition Ψ N e a t ∧ ∀ ψ ∈ Ψ, subringInProof_5 t (N * ψ) Y
def ValuationSubringVolumeCondition : Prop := ∀ n R : ℕ, ContainsSpecialLinearImpl R → n ≤ R → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, SiegelModularVarieties.IntegralClosureBounds.HsImpl T (x i) Y (2 ^ Y)) →
  Module.finrank (submoduleMatrix_5 T) (IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x)) ≤ Y → (∀ φ : subringInProof_12 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ E 2 R ∧ ∀ 𝔪 : Ideal (subringInProof_15 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : subringInProof_15 T) ∈ 𝔪
def ContainsSpecialLinearIsIntegral : Prop := ∀ (ζ : ℂ) R, ContainsSpecialLinearImpl R → IsIntegral ℤ ζ → IsAlgebraicSubringCondition R ζ → ∃ c : ℕ, c ≤ E 5 R ∧ 0 < c ∧ U.IsOpenAnalyticOnNhdCondition c ζ ∧
  (∀ O σ, O.valuation (c : ℂ) = 1 → IsAlgebraicValuationCondition O σ → σ ζ = ζ) ∧
  ∀ (k : snocLast) [NumberField k], ∃ (k' : snocLast) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * c

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ)
def MvPolynomialMatrixCondition_7 (R : ℕ) : Prop := ∀ c₀, ∃ 𝓟 : Set (MvPolynomial (Fin (C.r 3)) ℂ), (∀ P ∈ 𝓟, matrixInProof_9 R P) ∧ ∀ u, subalgebraMvPolynomial C u →
  ((∀ P ∈ 𝓟, eval u P = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ totalDegreeEqAeval (C.θ 3) c₀ x = u)
def ElimZeroCondition (R : ℕ) : Prop := ContainsSpecialLinearImpl R ∧ C.r 3 + 2 ≤ R ∧ IsAlgebraicSubringCondition R ζ ∧ MvPolynomialMatrixCondition_7 C R
def ValuationSubringValuationCondition_3 (m c : ℕ) : Prop := ∀ l Y (Λ : Ls C ζ m l Y), 2 ≤ Y → ∀ x ∈ D.X, ∀ c₀, C.θ 3 x c₀ ≠ 0 → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, totalDegreeEqAeval (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def SubalgebraFinrankCondition_7 (t : Bool) (m₀ m c : ℕ) : Prop := ∀ y (k : snocLast) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.subalgebraInProof k y →
  C.DerivationMvPolynomialCondition k y η → LieValuationPrimesCondition_3 D U y → D.AddSubmonoidFormIsHomogeneousData U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (notInPrime C y O ↔ ¬ t) ∧ (t → ∃ σ, IsAlgebraicValuationCondition O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPositionImpl C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ cardSup ∈ ℱ,
    ∃ (I : CardZModCondition C m) (x : _) (k' : snocLast) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ RelativeInequalityAt I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ PrimeValuationCondition I ζ m₀ c P' x y' v cardSup w
theorem subringIff_10 (t : Bool) : H.arithmeticActionSubring t ↔ SubmonoidEndCondition fun _ C ζ => ∀ m₀, ExpSymCharZeroCondition C → ∃ m c, SubalgebraFinrankCondition_7 C ζ t m₀ m c := Iff.rfl
def RangeGenCondition : Prop := SubmonoidEndCondition fun _ C ζ => ∀ m R, ElimZeroCondition C ζ R → m ≤ R → ValuationSubringValuationCondition_3 C ζ m (A 3 R)
open Classical in
def IsCompactSpanBoundCondition : Prop := SubmonoidEndCondition fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, ExpSymCharZeroCondition C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p)) →
  ContainsSpecialLinearImpl X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → ValuationSubringValuationCondition_3 C ζ m₀ X → (∀ ψ ∈ Ψ, subringInProof_5 t (N * ψ) X) →
  ∀ a m (I : CardZModCondition C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : snocLast) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), DepCondition Ψ N e a t → I.c₀ = c₀ → ¬ I.t → RelativeInequalityAt I ζ x (fun i => y i) → E 9 X ≤ P → y I.z ≠ 0 →
    LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → PrimeValuationCondition I ζ m₀ (E 9 X) P x y v 𝒬 w
def arithmeticActionSubring (t : Bool) : Prop := SubmonoidEndCondition fun _ C ζ => ∀ m₀ R, ElimZeroCondition C ζ R → m₀ ≤ R → ExpSymCharZeroCondition C → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ SubalgebraFinrankCondition_7 C ζ t m₀ m c
def ValuationCondition_20 : Prop := ContainsSpecialLinearCharZero → PtsTailGtCondition → OrderIntermediateFieldCondition → ValuationSubringVolumeCondition → SubringMvPolynomialCondition_3 → MvPolynomialAevalCondition_10 → RangeGenCondition
def MeasureNNRealCondition : Prop := PtsTailGtCondition → SubringSpanBoundCondition → MvPolynomialAevalCondition_10 → ForAllDataIsLocalRingCondition → ForAllDataValuationSubringCondition → N.ValueGroupValuationSubringCondition → IsCompactSpanBoundCondition
def ValuationCondition_19 : Prop := ContainsSpecialLinearCharZero → ContainsSpecialLinearIsIntegral → RangeGenCondition → SubringSpanBoundCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5 → arithmeticActionSubring true
def SubmoduleConditionTorsionPoints : Prop := ContainsSpecialLinearCharZero → SubringComapIdentityCondition → PtsTailGtCondition → OrderIntermediateFieldCondition → CharZeroIsAlgClosedCondition_44 → ContainsSpecialLinearIsIntegral → RangeGenCondition → IsCompactSpanBoundCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldFinrankCondition_2 → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5 → arithmeticActionSubring false
end PureShimuraBounds.IdealMvPolynomialCondition_6
