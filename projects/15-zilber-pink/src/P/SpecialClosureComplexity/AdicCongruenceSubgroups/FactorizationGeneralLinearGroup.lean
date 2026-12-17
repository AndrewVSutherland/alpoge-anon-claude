import P.SpecialClosureComplexity.AdicRootDecompositions.RelativeInequalityAt
import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix NumberField
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open E (snocLast PushLamCondition)
open SpecialClosureComplexity (EvalElimCondition subgroupInProof_4 MatrixOverCondition DimFinrankCondition KeepKeepData SubalgebraEndIdemSupportIdentityData aevalIdentity_2 algebraMapIdentity_3 MatrixSubmoduleCondition_6 MvPolynomialEvalCondition_6 InlCondition MatrixSubmoduleCondition_5 MatrixZModCondition SubmoduleSubmoduleCondition SubmoduleEqvCondition SubalgebraInsertCondition LogCardCondition_3 submoduleInProof_31)
open InvariantKernel (matrixInProof_8 instValuationSubringMax PlaceValuationIdentityCondition)
open W (IsStarProjectionCondition PrimeMatrixCondition aevalIff_2 RankMatrixCondition matrixInProof_6)

abbrev PrImpl := Nat.Primes
abbrev subalgebraInProof_2 (n : ℕ) := GL (Fin n) ℚ
section
variable {n : ℕ}
def existsCastSubmatrix (l : ℕ) [Fact l.Prime] : subalgebraInProof_2 n →* SubsemiringDepSubringCondition n l := GeneralLinearGroup.map (Rat.castHom ℚ_[l])
def existsIsUnitFactorial : memPts n →* subalgebraInProof_2 n := GeneralLinearGroup.map (Int.castRingHom ℚ)
def matrixValuationSubring {l : ℕ} [Fact l.Prime] (v : valuationSubringInProof l) : SubsemiringDepSubringCondition n l →* GL (Fin n) ℂ := GeneralLinearGroup.map v.κ
def idealEqTop {a b : Type} (R : Type) [CommRing R] (A : Matrix a b ℤ) : Matrix a b R := A.map Int.cast
def LstSubgroupCondition (L : LieLattice n) (a : MatrixMvPolynomialCondition n ℂ) (u : ℂ) (g : FlipCondition n ℂ) : Prop := ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = u ^ i • y
end
def Q (D : Dt) : Subgroup (subalgebraInProof_2 D.n) := G D.L ℚ ⊓ .closure {g | D.Hom D g.1}
def SubsemiringDepAevalIffCondition : Prop := ∀ D : Dt, (∀ g ∈ G D.L ℚ, (∀ l : PrImpl, existsCastSubmatrix l g ∈ G D.L ℚ_[l]) ∧ (g ∈ Q D ↔ D.subsemiringDep D g.1) ∧
    ((∃ x ∈ D.X, aevalIff_2 g.1 x ∈ D.X) → g ∈ Q D)) ∧
  (∀ (M : ℕ) g, 0 < M → ((∀ l : PrImpl, Bd (subIffIdeal l) ‖(M : ℚ_[l])‖⁻¹ (existsCastSubmatrix l g)) ↔ MvPolynomialIsHomogeneousCondition_2 M g.1) ∧ (3 ∣ M →
    (g ∈ (D.subMembership M).map existsIsUnitFactorial ↔ g ∈ Q D ∧ ∀ l : PrImpl, existsCastSubmatrix l g ∈ mvPolynomialInProof_23 D.L (subIffIdeal l) ‖(M : ℚ_[l])‖))) ∧
  ∀ (q : ℕ) α, D.Hom D α → q.Coprime 3 → SubgroupZModCondition.Eqv q 3 α 1 → ∃ g ∈ Q D, g.1 = α
def SubmoduleCardCondition_2 : Prop := ∀ D, IsStarProjectionCondition D → ∀ (T : Finset PrImpl) (g : ∀ l : PrImpl, SubsemiringDepSubringCondition D.n l) (M : ℕ), 0 < M → (∀ l ∈ T, g l ∈ subgroupInProof_27 D.L ℚ_[l]) →
  (∀ l ∉ T, g l = 1) → ∃ q ∈ Q D, ∀ l : PrImpl, (g l)⁻¹ * existsCastSubmatrix l q ∈ mvPolynomialInProof_23 D.L (subIffIdeal l) ‖(M : ℚ_[l])‖

structure subgroupInProof_12 (D : Dt) (M : ℕ) (δ w : subalgebraInProof_2 D.n) where
  (K' P : ∀ l : PrImpl, Subgroup (SubsemiringDepSubringCondition D.n l))
  t : ∀ l : PrImpl, SubsemiringDepSubringCondition D.n l
  e : ∀ l : PrImpl, FlipCondition D.n ℚ_[l]
  (I J : PrImpl → ℕ)
  T : Finset PrImpl
  pos : IsStarProjectionCondition D ∧ 0 < M ∧ 3 ∣ M ∧ ∀ l, l ∈ T ↔ l.1 ∣ M
  lo : ∀ l, idealMvPolynomial_2 D.L (K' l) (P l) (existsCastSubmatrix l δ) (existsCastSubmatrix l w) (t l) (e l) (M.factorization l) (I l) (J l)
  q0 : ∃ q ∈ Q D, ∀ l, (t l)⁻¹ * existsCastSubmatrix l q ∈ K' l
section
variable {D : Dt} {M : ℕ} {δ w : subalgebraInProof_2 D.n} (g : subgroupInProof_12 D M δ w)
def subgroupInProof_12.Γ : Subgroup (memPts D.n) := D.subMembership 3 ⊓ ⨅ l, (g.K' l).comap ((existsCastSubmatrix l).comp existsIsUnitFactorial)
def subgroupInProof_12.subringMvPolynomial : Set (subalgebraInProof_2 D.n) := {q | q ∈ Q D ∧ ∀ l, ∃ k ∈ g.P l, (k * g.t l)⁻¹ * existsCastSubmatrix l q ∈ g.K' l}
def subgroupInProof_12.SubmoduleLiftCondition (R : Finset (subalgebraInProof_2 D.n)) : Prop := ↑R ⊆ g.subringMvPolynomial ∧ ∀ q ∈ R, ∀ q' ∈ R, (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧
  (existsCastSubmatrix l q')⁻¹ * d * existsCastSubmatrix l q ∈ subgroupInProof_7 D.L l) → q = q'
end
def SubmoduleLamCondition_2 : Prop := ∀ (D : Dt) M δ w (g : subgroupInProof_12 D M δ w), MatrixZModCondition D g.Γ M ∧ (∀ q ∈ g.subringMvPolynomial, MvPolynomialIsHomogeneousCondition_2 M q.1) ∧ ∃ R R' : Finset (subalgebraInProof_2 D.n),
  R' ⊆ R ∧ ↑R ⊆ g.subringMvPolynomial ∧ R.card ≤ 2 * M ^ (3 * D.n ^ 2) ∧ (∀ q ∈ g.subringMvPolynomial, ∃ q' ∈ R, q'⁻¹ * q ∈ g.Γ.map existsIsUnitFactorial) ∧ g.SubmoduleLiftCondition R' ∧
    R'.card = ∏ l ∈ g.T, g.J l
def SubalgebraSubMembershipCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Dt) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : subalgebraInProof_2 D.n × subalgebraInProof_2 D.n → Set (subalgebraInProof_2 D.n)), D.n ≤ n →
  RankMatrixCondition D 3 k z Δ → MatrixZModCondition D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ MvPolynomialIsHomogeneousCondition_2 N a.1) ∧
          ∀ γ ∈ (D.subMembership 3).map existsIsUnitFactorial, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (subalgebraInProof_2 D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map existsIsUnitFactorial) →
  SubmoduleSubmoduleCondition D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, aevalIff_2 δ.1.1 x = x ∧ aevalIff_2 δ.2.1 x = x ∧ y = aevalIff_2 g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def SubgroupAevalIffCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Dt) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : subgroupInProof_12 D M δ w), D.n ≤ n → RankMatrixCondition D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ MvPolynomialIsHomogeneousCondition_2 N a.1 ∧ aevalIff_2 a.1 x = x) →
  SubmoduleSubmoduleCondition D g.Γ {y | ∃ q ∈ g.subringMvPolynomial, y = aevalIff_2 q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)

structure Bc (D D₁ : Dt) (F : snocLast) (ε : FlipCondition D.n ℂ) (q : ℕ) where
  ι : Matrix (Fin D₁.n) (Fin D.n) ℤ
  J : Matrix (Fin D₁.n) (Fin D.n) ℂ
  J' : Matrix (Fin D.n) (Fin D₁.n) ℂ
  m : ℕ
  O : Fin m → FlipCondition D₁.n ℤ
  X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ
  s : Finset (ℂ ≃+* ℂ)
  toAffinePoint : IsStarProjectionCondition D₁ ∧ 0 < q ∧ PrimeMatrixCondition D D₁ (idealEqTop ℚ ι) 1 q ∧ (isKillingDistinct D₁.L ℤ).det ∣ q ∧ ∀ ω ∈ W.TrdegOverCondition_2 D, ∃ ω' ∈ W.TrdegOverCondition_2 D₁, idealEqTop ℚ ι * ω = ω' * idealEqTop ℚ ι
  one : ∑ i, O i * ι * X i = 1 ∧ ∀ i, E.TrdegOverCondition_2 D₁ ⊤ (O i)
  jjImpl : J' * J = ε ∧ J * ε = J ∧ ε * J' = J' ∧ J * J' * idealEqTop ℂ ι = J ∧ J * J' ∈ cenImpl D₁.L ℂ ∧ (∀ ω ∈ cenImpl D₁.L ℂ, ∃ z : ℂ, ω * J = z • J) ∧
    ∀ a, ad D₁.L ℂ (J *ᵥ a) = J * ad D.L ℂ a * J'
  rat : IntegralBoundLieCondition F J ∧ IntegralBoundLieCondition F J' ∧ MatrixCastCondition q J ∧ MatrixCastCondition q J' ∧ (∀ σ : ℂ ≃+* ℂ, (¬ ValuationAlgebraMapCondition F σ (.refl ℂ) → J' * J.map σ = 0) ∧ ∃! τ, τ ∈ s ∧ ValuationAlgebraMapCondition F σ τ) ∧
    ∑ σ ∈ s, (J * J').map σ = 1
def subringInProof_7 (F : snocLast) : Prop := FiniteDimensional ℚ F ∧ ∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z
def NumberFieldSubringCondition_2 : Prop := ∀ D, IsStarProjectionCondition D → ∀ f, ∃ c : ℕ, ∀ (F : snocLast) [NumberField F] (ε : FlipCondition D.n ℂ), subringInProof_7 F → Module.finrank ℚ F ≤ f → IntegralBoundLieCondition F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ cenImpl D.L ℂ → (∀ ω ∈ cenImpl D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : Dt) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (Bc D D₁ F ε q)
section
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)
def Bc.ext (R : Type) [CommRing R] (k : FlipCondition D.n R) : FlipCondition D₁.n R := ∑ i, idealEqTop R (b.O i * b.ι) * k * idealEqTop R (b.X i)
def Bc.mvPolynomialInProof_6 (A : subalgebraInProof_2 D₁.n) (A₀ : FlipCondition D.n ℂ) : Prop := A ∈ G D₁.L ℚ ∧ b.J' * matrixInProof_8 A.1 = A₀ * b.J'
def Bc.algebraicIndependentEqZero (R : Finset (subalgebraInProof_2 D₁.n)) : Finset (submoduleInProof_31 D D₁) := R.image fun a => a⁻¹.1 * idealEqTop ℚ b.ι
structure Bc.SubmoduleParSubalgebraMatrixBindData {l : ℕ} [Fact l.Prime] (v : valuationSubringInProof l) (L : snocLast) (e₀ : FlipCondition D.n ℂ) (h₀ x₀ : MatrixMvPolynomialCondition D.n ℂ) (e₁ e : FlipCondition D₁.n ℚ_[l])
    (h h' x : MatrixMvPolynomialCondition D₁.n ℚ_[l]) : Prop where
  on : b.J' * e₁.map v.κ = b.J' ∧ b.J' * e.map v.κ = e₀ * b.J' ∧ b.J' *ᵥ (v.κ ∘ h) = h₀ ∧ b.J' *ᵥ (v.κ ∘ x) = x₀
  off : ∀ σ : ℂ ≃+* ℂ, (¬ ∃ ρ, v.commuteInProof ρ ∧ ValuationAlgebraMapCondition F σ ρ) → b.J'.map σ * e₁.map v.κ = 0 ∧
    (ValuationAlgebraMapCondition L σ (.refl ℂ) → b.J'.map σ *ᵥ (v.κ ∘ h') = h₀) ∧ (b.J'.map σ *ᵥ (v.κ ∘ h') = 0 ∨
      ∃ ρ, v.commuteInProof ρ ∧ ValuationAlgebraMapCondition (L ⊓ F) σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h') = ρ ∘ h₀)
end
def IsAlgClosedIsTranscendenceBasis (P : ∀ {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ}, Bc D D₁ F ε q → Prop) : Prop :=
  ∀ D D₁ F ε q (b : Bc D D₁ F ε q), ε ∈ cenImpl D.L ℂ → P b
def PtsMatrixCondition : Prop := IsAlgClosedIsTranscendenceBasis fun {D D₁ F ε _} b => (∀ (K : Type) [Field K] (κ : K →+* ℂ), ∃ Φ : G D.L K →* G D₁.L K, ∀ k,
    (Φ k).1.1 = b.ext K k.1.1 ∧ (Φ k).1.1 * idealEqTop K b.ι = idealEqTop K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ) ∧
  (∀ A₀ ∈ G D.L ℂ, IntegralBoundLieCondition F A₀.1 → ∃ A, b.mvPolynomialInProof_6 A A₀.1) ∧ ∀ (σ : ℂ ≃+* ℂ), ∀ k ∈ G D₁.L ℂ, ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ

structure subalgebraInProof (D D' : Dt) where
  (y x x' : MatrixMvPolynomialCondition D.n ℝ)
  (U 𝔱 divisorsInProof_3 : CoeffConstantZeroCondition D.n)
  t : MatrixMvPolynomialCondition D.n ℤ
  U' : CoeffConstantZeroCondition D'.n
  β : submoduleInProof_31 D D'
  e : FlipCondition D.n ℂ
  e' : FlipCondition D'.n ℂ
  ψ : Matrix (Fin D'.n) (Fin D.n) ℂ
  (p p' N : ℕ)
  F : snocLast
structure EmbeddingDimAddSubgroupToOverData {D D' : Dt} (i : subalgebraInProof D D') (c q : ℕ) where
  (δ δ' : FlipCondition D.n ℚ)
  R : MemLineSpanInclData D.L (integralBound i.𝔱)
  R' : MemLineSpanInclData D.L (integralBound i.divisorsInProof_3)
  (L L' : snocLast)
  ε : FlipCondition D.n ℂ
  μ : MatrixMvPolynomialCondition D.n ℂ
  w : GL (Fin D.n) ℂ
  u : ℂ
  hy : IsStarProjectionCondition D ∧ D.valuationPrimes i.U i.y ∧ KeepKeepData i.ψ i.U i.U' i.β i.e i.e' ∧ i.p.Prime ∧ i.p'.Prime ∧ (i.p * i.p').Coprime 3 ∧
    i.p * i.p' ∣ q ∧ MvPolynomialEvalCondition_6 D i.F i.e i.divisorsInProof_3 ∧ IsLeast {N | MatrixSubmoduleCondition_6 i.ψ (i.p * i.p') N} i.N
  rtImpl : SubmoduleMatrixCondition i.x δ R L q ∧ SubmoduleMatrixCondition i.x' δ' R' L' q ∧ Module.finrank ℚ ↥(L ⊔ L') ≤ c
  detBound : intermediateFieldInProof_6 D i.U i.𝔱 i.t i.e ε μ w q ∧ algebraMapIdentity_3 D i.U i.t ≤ i.divisorsInProof_3 ∧ matrixInProof_9 D.L D'.L i.e i.e' i.ψ ∧ R.submoduleInProof_25 i.e ∧ R'.submoduleInProof_25 i.e ∧ MatrixCastCondition q i.e
  pd : ∀ v : Val ℂ, v.ν (i.p * i.p') = 1 → RangeIsAlgClosedCondition D'.L R v R' c (v.ν q)⁻¹ i.e i.e' i.ψ
  fl : subringInProof_7 i.F ∧ (∀ z ∈ L, star z = z → z ∈ i.F) ∧ IntegralBoundLieCondition (L ⊓ i.F) i.e ∧ IntegralBoundLieCondition (L ⊓ i.F) ε ∧ IntegralBoundLieCondition (L ⊓ i.F) i.ψ ∧
    (∀ (l : PrImpl) (v : valuationSubringInProof l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧ ∀ σ, v.commuteInProof σ → ∃ τ ∈ s, ValuationAlgebraMapCondition i.F σ τ) ∧
    ∃ (_ : NumberField i.F) (_ : NumberField ↥(L ⊔ i.F)), (discr i.F).natAbs + (discr ↥(L ⊔ i.F)).natAbs ≤ q
  un : u ∈ L ∧ u * star u = 1 ∧ IsIntegral ℤ (q * u) ∧ ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1
def LieFullCondition : Prop := ∀ D D' : Dt, IsStarProjectionCondition D → ∃ c₀, ∀ c, c₀ ≤ c → ∀ f, ∃ n C : ℕ, ∀ P : Polynomial ℚ, ∃ (K : snocLast) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → DimFinrankCondition D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' divisorsInProof_3 δ' N, subgroupInProof_4 D y U t B → PushLamCondition D' U' y' →
      (∃ N ≤ B, D'.MatrixSubmoduleCondition (aevalIdentity_2 D' U') N) → KeepKeepData ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → SubalgebraEndIdemSupportIdentityData ψ p E δ →
      DimFinrankCondition D y U t E x' divisorsInProof_3 δ' → SubalgebraEndIdemSupportIdentityData ψ p' E δ' → MvPolynomialEvalCondition_6 D K e divisorsInProof_3 → IsLeast {N | MatrixSubmoduleCondition_6 ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (EmbeddingDimAddSubgroupToOverData ⟨y, x, x', U, 𝔱, divisorsInProof_3, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
section
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q : ℕ}
structure periodPair_4 (s : EmbeddingDimAddSubgroupToOverData i c q) where
  (h x E F hw : MatrixMvPolynomialCondition D.n ℂ)
  B : Prop
  𝓛 : Finset PrImpl
  a : PrImpl → ℕ
  v : ∀ l : PrImpl, valuationSubringInProof l
  r : PrImpl → ℝ
  evalEqSuccAbove : TotalDegreeValuationSubringCondition s.R (integralBound i.divisorsInProof_3) c i.e s.μ h x E F hw B
  pl : ∀ l ∈ 𝓛, ¬ l.1 ∣ i.p * i.p' ∧ 0 < a l ∧ l.1 ^ a l ∣ i.N ∧ 0 < r l ∧ r l * l.1 ^ (2 * a l - 2) < 1 ∧
    r l ^ c ^ 3 * l.1 ^ a l ≤ 1 ∧ FiltrationStabilizerIndexBound D.L (v l).toVal (integralBound i.𝔱) c i.e i.ψ h hw (r l)
def periodPair_4.N {s : EmbeddingDimAddSubgroupToOverData i c q} (τ : periodPair_4 s) : ℕ := ∏ l ∈ τ.𝓛, l.1 ^ τ.a l
structure SubalgebraSubgroupFactorizationData {s : EmbeddingDimAddSubgroupToOverData i c q} (τ : periodPair_4 s) (c₁ C C' q₁ : ℕ) where
  D₁ : Dt
  b : Bc D D₁ i.F s.ε q₁
  M : ℕ
  (δ w : subalgebraInProof_2 D₁.n)
  g : subgroupInProof_12 D₁ M δ w
  d : ∀ l ∈ τ.𝓛, subInProof_13 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (existsCastSubmatrix l δ) (existsCastSubmatrix l w) (g.t l)
  num : q ∣ q₁ ∧ D₁.n + c ≤ c₁ ∧ Module.finrank ℚ i.F ≤ c₁ ∧ M.Coprime (i.p * i.p') ∧ M ∣ q₁ ^ C' * τ.N ^ 2
  mulIdentity_9 : δ ≠ 1 ∧ b.mvPolynomialInProof_6 w s.w.1 ∧ ∀ a ∈ [δ, w], a ∈ Q D₁ ∧ MvPolynomialIsHomogeneousCondition_2 q₁ a.1 ∧ aevalIff_2 a.1 (aevalIff_2 (idealEqTop ℚ b.ι) i.x) = aevalIff_2 (idealEqTop ℚ b.ι) i.x
  on : ∀ l (m : l ∈ τ.𝓛), l ∈ g.T ∧ g.K' l = (d l m).K' ∧ g.P l = (d l m).P C ∧ g.e l = (d l m).e ∧
    g.I l * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * g.J l ∧ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 ∧
    b.SubmoduleParSubalgebraMatrixBindData (τ.v l) s.L i.e τ.h τ.x (d l m).e₁ (d l m).e (d l m).h (d l m).h' (d l m).x
  off : ∀ l ∉ τ.𝓛, g.K' l = subgroupInProof_7 D₁.L l ∧ g.P l = mvPolynomialInProof_23 D₁.L (subIffIdeal l) (l.1 ^ (3 * M.factorization l))⁻¹ ∧ g.e l = 0 ∧ g.I l = 1 ∧ g.J l = 1
end
def DerivationSubringCondition (P : ℕ → ∀ {D D' : Dt} {i : subalgebraInProof D D'} {c q : ℕ}, EmbeddingDimAddSubgroupToOverData i c q → Prop) : Prop := ∀ D D' : Dt, ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (i : subalgebraInProof D D') q (s : EmbeddingDimAddSubgroupToOverData i c q), P C s
def SubalgebraFactorialCondition : Prop := DerivationSubringCondition fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : periodPair_4 s, i.N ≤ (q * τ.N) ^ C
def CharZeroIsAlgClosedCondition_3 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : Dt) (i : subalgebraInProof D D') c q q₁ (s : EmbeddingDimAddSubgroupToOverData i c q) (τ : periodPair_4 s) (b : Bc D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (isKillingDistinct D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.mvPolynomialInProof_6 w s.w.1 → b.mvPolynomialInProof_6 δ δ₀ → LstSubgroupCondition D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).commuteInProof ρ → ValuationAlgebraMapCondition i.F ρ (.refl ℂ) → ValuationAlgebraMapCondition s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : subInProof_13 D₁.L l c₁ (τ.a l) β τ.B (existsCastSubmatrix l δ) (existsCastSubmatrix l w) t₀), d.t₀ = t₀ ∧ b.SubmoduleParSubalgebraMatrixBindData (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def logBound_19 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : Dt) (i : subalgebraInProof D D') c q q₁ (s : EmbeddingDimAddSubgroupToOverData i c q) (τ : periodPair_4 s) (b : Bc D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).commuteInProof ρ → ValuationAlgebraMapCondition i.F ρ (.refl ℂ) → ValuationAlgebraMapCondition s.L ρ (.refl ℂ)) →
  ∃ (δ w t : subalgebraInProof_2 D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.mvPolynomialInProof_6 w s.w.1 ∧ b.mvPolynomialInProof_6 δ δ₀ ∧ LstSubgroupCondition D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ MvPolynomialIsHomogeneousCondition_2 (q₁ ^ C) a.1 ∧ aevalIff_2 a.1 (aevalIff_2 (idealEqTop ℚ b.ι) i.x) = aevalIff_2 (idealEqTop ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ comapIffValuation_2 {δ.1, w.1} ∧
    ∀ l : PrImpl, (l.1 ∣ i.p * i.p' → Bd (subIffIdeal l) 1 (existsCastSubmatrix l t)) ∧ (l ∉ τ.𝓛 → Bd (subIffIdeal l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (existsCastSubmatrix l t)) ∧ (l ∈ τ.𝓛 →
      Bd (subIffIdeal l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (existsCastSubmatrix l t) ∧ ∀ β t₀ (d : subInProof_13 D₁.L l c₁ (τ.a l) β τ.B (existsCastSubmatrix l δ) (existsCastSubmatrix l w) t₀),
        b.SubmoduleParSubalgebraMatrixBindData (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → Bd (subIffIdeal l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * existsCastSubmatrix l t))
def SubalgebraFinrankCondition_3 : Prop := ∀ D D' : Dt, ∀ c f, ∃ c₁ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ (i : subalgebraInProof D D') q (s : EmbeddingDimAddSubgroupToOverData i c q) (τ : periodPair_4 s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : periodPair_4 s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (SubalgebraSubgroupFactorizationData τ' c₁ C C' q₁)
def FinrankConditionDimCondition (P : ℕ → ∀ {D D' : Dt} {i : subalgebraInProof D D'} {c q : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s} {c₁ C C' q₁ : ℕ}, SubalgebraSubgroupFactorizationData τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, ∃ C₀, ∀ C C', C₀ ≤ C → ∃ k, ∀ (D D' : Dt) (i : subalgebraInProof D D') q (s : EmbeddingDimAddSubgroupToOverData i c q) (τ : periodPair_4 s) q₁ (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁), P k κ
end PureShimura.AdicIndexBounds
