import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix MvPolynomial NumberField

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (s : DepTauCardDepData) (K : IntermediateField ℚ ℂ) (N : ℕ)
structure DomIsDomainIsUnitSubringData where
  R : Type
  [ring : CommRing R]
  dom : IsDomain R
  o : 𝓞 K →+* R
  un : IsUnit (N : R)
  t : Fin s.m → R
  etaleLam : (eval₂Hom o t).Etale
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → MatrixMvPolynomialCondition s.N R
  evalEqZero_7 : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  flipCondition : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  i : Fin (C.r 3)
  f : Fin (C.r 3) → R
  aevalIdentity_3 : ∃ T ∈ C.𝒯 3, ∀ j ∈ T, IsUnit (f j)
  eta : ∃ h : Rˣ, h.1 ∈ Subring.closure (Set.range o ∪ Set.range f) ∧
    (Subring.closure (insert h⁻¹.1 (Set.range o ∪ Set.range f))).subtype.Etale
  subringInProof_3 : (R →+* ℂ) → MatrixMvPolynomialCondition D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  all : ∀ x, (∃ y E, subringInProof_3 x y E) ↔ ∀ a, x (o a) = (a : K)
  fr : ∀ x y E, subringInProof_3 x y E → y ∈ D.X ∧ Frame s y E ∧ (∀ j, x (f j) * C.θ 3 y i = C.θ 3 y j) ∧ ∀ y' E', subringInProof_3 x y' E' ↔
    ∃ γ ∈ D.subMembership 3, y' = arithmeticAction γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  prodLeNorm : ∀ x y E w, subringInProof_3 x y E → D.MetricBallCondition w → w 0 = y → ∃ (ξ : ℂ → R →+* ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), ξ 0 = x ∧ F 0 = E ∧
    ∀ᶠ z in nhds (0 : ℂ), subringInProof_3 (ξ z) (w z) (F z) ∧ (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
      ((ad s.L ℂ (∑ j, deriv (ξ · (t j)) z • fun c' => ξ z (A j c')) * F z) c k) z
attribute [instance] DomIsDomainIsUnitSubringData.ring
variable {K N}
structure placeMax (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)) : Prop where
  fin : 𝒢.Finite ∧ FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K
  gen : ∀ y ∈ D.X, ∃ g ∈ 𝒢, ∃ x E, g.subringInProof_3 x y E
  evalEqFderiv : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : valuationSubringInProof p) y, MvPolynomialIsHomogeneousCondition_4 v C y → ∃ g ∈ 𝒢, ∃ x E, g.subringInProof_3 x y E ∧ ∀ r, x r ∈ v.V
  overSpec : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ (σ : ℂ ≃+* ℂ) d α β x x' y y' E E' F F' u u' (c : FlipCondition s.N ℂ), (∀ a ∈ K, σ a = a) → DenEqvCondition D D d α →
    C.SrcTgtCoreConditionToRData σ y y' u → C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero β y') u' → SrcSubMembershipConstSrcData u u' α β → g.subringInProof_3 x y E → g'.subringInProof_3 x' (algebraicIndependentEqZero α y) E' →
    g.subringInProof_3 (σ.toRingHom.comp x) y' F → g'.subringInProof_3 (σ.toRingHom.comp x') (algebraicIndependentEqZero β y') F' → E' * idealEqFinrank α = c * E → F' * idealEqFinrank β = c.map σ * F
  int : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : valuationSubringInProof p), ∀ d ∈ ActValidCondition D.n p, ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ α x x' y E E' (c : FlipCondition s.N ℂ),
    DenEqvCondition D D d α → g.subringInProof_3 x y E → g'.subringInProof_3 x' (algebraicIndependentEqZero α y) E' → (∀ r, x r ∈ v.V) → (∀ r, x' r ∈ v.V) → E' * idealEqFinrank α = c * E → ∀ i j, c i j ∈ v.V
variable {p : ℕ} [Fact p.Prime] (v : valuationSubringInProof p) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l)
structure EtaleCoordinatesSubringSubtypeData (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)) (δ : FlipCondition D.n ℚ) (𝒜 : ∀ M, Set (EtaleCoordinates v C s M))
    (Φ : ∀ {M} (a : EtaleCoordinates v C s M), (a.R →+* a.R) → FlipCondition s.N a.R) : Prop extends EtaleCoordinatesMeetSubringXData v C s H δ 𝒜 Φ where
  ballContinuousAt : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.subringInProof_3 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.subringInProof_3 ξ y' E' ↔ g.subringInProof_3 (v.V.subtype.comp (ξ.comp j)) y' E'
  idealMembership_2 : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', OverSpecOpensData a i f → OverSpecOpensData b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (finiteIndexInProof : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = finiteIndexInProof (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = finiteIndexInProof
def ContainsSpecialLinearIntermediate_5 (S : EvenAevalIdentityValuationData) : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), s.L = H.L ∧ ChevalleyGroups.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ placeMax (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : valuationSubringInProof p, (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, EtaleCoordinatesSubringSubtypeData (S.C D) s v H 𝒢 δ 𝒜 Φ))
def ForAllDataValuationSubringCondition_3 : Prop := ChevalleyGroups.ForAllDataInProof fun H c Λ => ∀ (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ) ν (s : Finset _), c < p → ϖ.1 = p →
  (∀ i, |H.wt i ⬝ᵥ ν| ≤ 1) → (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν = 1) → Set.encard {S : Set (FlipCondition _ ℚ_[p]) |
    ∃ k ∈ ChevalleyGroups.G H Λ (PadicInt.subring p), S = (k * H.finrankEqSubmodule ν ϖ * ·) '' ChevalleyGroups.G H Λ (PadicInt.subring p)} < (2 * p ^ s.card : ℕ)

end PureShimura.matrixInProof_3
