import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearIntermediate
import P.PadicFrobeniusMethod.LocalFrobeniusData.LieFinrankCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : valuationSubringInProof p} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {M : ℕ} (a : EtaleCoordinates v C s M)
def ReadCondition {M' : ℕ} (a' : EtaleCoordinates v C s M') (η : a'.R →+* a.R) : Prop := (∀ i, η (a'.t i) = a.t i ∧ ∀ c, η (a'.A i c) = a.A i c) ∧ Over a a' η 1 1
def IsOpenIsConnectedCondition (a' : EtaleCoordinates v C s M) (h : a.R) (η : a.R →+* a'.R) : Prop := ReadCondition a' a η ∧ IsUnit (η h) ∧
  (∀ r, ∃ r₀ k, (p : a'.R) ∣ η h ^ k * r - η r₀) ∧ (∀ r, (p : a'.R) ∣ η r → (p : a.R) ∣ r) ∧
  (∀ x y E, a.subringInProof_3 (RingHom.comp x η) y E → a'.subringInProof_3 x y E) ∧ ∀ (T : Type) [CommRing T] (f : a.R →+* T),
    IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! f' : a'.R →+* T, f'.comp η = f
variable (v C s) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (𝒜 : ∀ M, Set (EtaleCoordinates v C s M))
structure IntermediateFieldAllSubringXData {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)) (r m : ℕ) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.subringInProof_3 x y E
  cover : ∀ M y, M.Coprime p → MvPolynomialIsHomogeneousCondition_4 v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.subringInProof_3 x y E
  subringEqOver : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → DenEqvCondition D D d α → y ∈ D.X → b.subringInProof_3 x' (algebraicIndependentEqZero α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.subringInProof_3 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, OverSpecOpensData a i f ∧ subalgebraInProof_69 a i f ∧ ∀ g, Bd v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.subringInProof_3 x y E → g y = (∑ l, c l * x (h l) : v.V)
  constantCoeffEqAlgebraMap : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' finiteIndexInProof, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp finiteIndexInProof η = ξ ∧ RingHom.comp finiteIndexInProof η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, MvPolynomialIsHomogeneousCondition_4 v C y → ∃ a ∈ 𝓕, ∃ x E, a.subringInProof_3 x y E
  hValuationStrictBound : ∀ (e : ℕ) i y, 0 < e → HasDerivAtCondition v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.subringInProof_3 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  withLpEqStar : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.subringInProof_3 x y E → b.subringInProof_3 x' y' E' →
    ∃ g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.subringInProof_3 x y E → b.subringInProof_3 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.subringInProof_3 x'' y E''
  ballContinuousAt : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.subringInProof_3 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.subringInProof_3 ξ y' E' ↔ g.subringInProof_3 (v.V.subtype.comp (ξ.comp j)) y' E'
  idealMembership_2 : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', OverSpecOpensData a i f → OverSpecOpensData b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (finiteIndexInProof : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = finiteIndexInProof (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = finiteIndexInProof
  sg : subringMvPolynomial v C s 𝒜
  tg : GeneralPositionCountCondition 𝒜
  idealEqP : CoprimeSubringCondition 𝒜
  dom : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ ∃ x y E, a.subringInProof_3 x y E
  loc : ∀ M, ∀ a ∈ 𝒜 M, ∀ h, ¬ (p : a.R) ∣ h → ∃ a' ∈ 𝒜 M, ∃ η, IsOpenIsConnectedCondition a a' h η
  subMembership : ∀ M, ∀ a ∈ 𝒜 M, (∃ M', M = 3 * M' ∧ M'.Coprime p) ∧ ∃ b ∈ 𝒜 3, ∃ j : b.R ≃+* a.R, ReadCondition a b j.toRingHom
  evalGtToSubring : ∀ σ (σ' : v.V →+* v.V) M y₀ subtypeInProof_4 u₀, v.ValuationValuationSubringCondition σ ∨ v.IsAlgebraicValuationCondition σ → (∀ x, (σ' x : ℂ) = σ x) → C.SrcTgtCoreConditionToRData σ y₀ subtypeInProof_4 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∃ c ∈ 𝒜 3, ∃ j : c.R ≃+* b.R, ReadCondition b c j.toRingHom ∧ ReadCondition a c (j.trans ι).toRingHom) ∧
      ∀ x y E y' u, a.subringInProof_3 x y E → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) (u₀ M) → ∃ E', b.subringInProof_3 ((σ'.comp x).comp ι.toRingHom) y' E'
  xInProof_2 : CoprimeSubmoduleSubmoduleCondition 𝒜 r m c 𝔱
  up : LieFinrankCondition 𝒜
  xInProof_4 : OverSubringCondition 𝒜
variable (Φ : ∀ {M} (a : EtaleCoordinates v C s M), (a.R →+* a.R) → FlipCondition s.N a.R)
structure BoundMaxOfFnData (c : MatrixMvPolynomialCondition D.n ℝ) (δ : FlipCondition D.n ℚ) : Prop where
  matrixPolynomial : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ, Lift a φ → polynomialInProof_2 a φ (Φ a φ)
  iso : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ c ∈ 𝒜 3, ∀ (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R), ReadCondition b c j.toRingHom →
    ReadCondition a c (j.trans ι).toRingHom → ∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → DenEqvCondition D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → AddSubgroupMonoEqZeroOfNegEqZeroOf (Φ a φ) → ∀ x y E, a.subringInProof_3 x y E →
    ∃ γ ∈ D.subMembership 3, frameInProof v C (δ * isAlgebraicIff γ.1) y ∧ ChartFrameTransition a a p φ (Φ a φ) (δ * isAlgebraicIff γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.subringInProof_3 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.subringInProof_3 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf (Φ b φ')
  aevalIdentity_6 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : FlipCondition s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (supportMemIdeal a (matrixNeNatAbs I)).map φ) * Φ a φ =
        p ^ k • Q
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → DenEqvCondition D D d α → a.subringInProof_3 x (algebraicIndependentEqZero α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  mvPolynomialDistinct_4 : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → AddSubgroupMonoEqZeroOfNegEqZeroOf (Φ a φ) → Nat.Coprime d p → DenEqvCondition D D d β → a.subringInProof_3 x (algebraicIndependentEqZero β c) E →
    ∃ γ ∈ D.subMembership 3, ∃ β', DenEqvCondition D D d β' ∧ δ * isAlgebraicIff γ.1 * β = β' * δ ∧ ChartFrameTransition a a p φ (Φ a φ) (δ * isAlgebraicIff γ.1) x (algebraicIndependentEqZero β c)
  inr : NonunitsCondition v C s H 𝒜 Φ
structure IntermediateFieldPhiIsDomainXData {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)) (r m : ℕ) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) (δ : FlipCondition D.n ℚ) :
    Prop extends IntermediateFieldAllSubringXData v C s H 𝒜 𝒢 r m c 𝔱, BoundMaxOfFnData v C s H 𝒜 Φ c δ where
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.subringInProof_3 x y E) ∧ ∀ φ, Lift a φ → polynomialInProof_2 a φ (Φ a φ)
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ subtypeInProof_4 u₀, v.ValuationValuationSubringCondition σ ∨ v.IsAlgebraicValuationCondition σ → (∀ x, (σ' x : ℂ) = σ x) → C.SrcTgtCoreConditionToRData σ y₀ subtypeInProof_4 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.subringInProof_3 x y E → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) (u₀ M) → ∃ E', b.subringInProof_3 ((σ'.comp x).comp ι.toRingHom) y' E'
  stabInProof_20 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ subringInProof_3 e g, EvalDistinctExpSymCondition a ι subringInProof_3 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', OverSpecOpensData b i' f' → ForAllDataStdCondition a b ι subringInProof_3 g i' f'
def PosLinMonLinData {p : ℕ} (v : valuationSubringInProof p) : Prop := IsAdicComplete (Ideal.span {(p : v.V)}) v.V ∧ ContainsSpecialLinearIntermediate_2 v
def ContainsSpecialLinearIntermediate (S : EvenAevalIdentityValuationData) : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), s.L = H.L ∧ ChevalleyGroups.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ placeMax (S.C D) s 𝒢 ∧
  ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ → ∀ v : valuationSubringInProof p, (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (PosLinMonLinData v → ∃ 𝒜 Φ, IntermediateFieldPhiIsDomainXData v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end PureShimura.matrixInProof_3
