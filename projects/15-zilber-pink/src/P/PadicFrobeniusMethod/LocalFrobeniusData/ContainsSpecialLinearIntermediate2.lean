import P.PadicFrobeniusMethod.LocalFrobeniusData.ForAllDataValuationSubringCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.CoprimeSubringCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : valuationSubringInProof p) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (s : DepTauCardDepData) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l)
  (𝒜 : ∀ M, Set (EtaleCoordinates v C s M)) (Φ : ∀ {M} (a : EtaleCoordinates v C s M), (a.R →+* a.R) → FlipCondition s.N a.R)
def NonunitsCondition : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), Lift a φ →
  ∃ g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def subringMvPolynomial : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.ValuationValuationSubringCondition σ ∨ v.IsAlgebraicValuationCondition σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : FlipCondition s.N ℂ), DenEqvCondition D D d α → a.subringInProof_3 x y E → b.subringInProof_3 x₁ (algebraicIndependentEqZero α y) E₁ → C.SrcTgtCoreConditionToRData σ y y' u →
    C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero β y') u₁ → SrcSubMembershipConstSrcData u u₁ α β → a.subringInProof_3 (σ'.comp x) y' E' → b.subringInProof_3 (σ'.comp x₁) (algebraicIndependentEqZero β y') E₁' →
    E₁ * idealEqFinrank α = k * E → E₁' * idealEqFinrank β = k.map σ * E'
def SubringCondition_34 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V) M, v.ValuationValuationSubringCondition σ → (∀ x, (σ' x : ℂ) = σ x) →
  ∀ a ∈ 𝒜 M, ∀ a' ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ b' ∈ 𝒜 M, ∀ (ι : b.R ≃+* a.R) (ι' : b'.R ≃+* a'.R),
  (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) → (∀ i, ι' (b'.t i) = a'.t i ∧ ∀ c, ι' (b'.A i c) = a'.A i c) →
  ∀ u₀ huValue, (∀ x y E y' u, a.subringInProof_3 x y E → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) u₀ → ∃ E', b.subringInProof_3 ((σ'.comp x).comp ι.toRingHom) y' E') →
  (∀ x y E y' u, a'.subringInProof_3 x y E → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) huValue → ∃ E', b'.subringInProof_3 ((σ'.comp x).comp ι'.toRingHom) y' E') →
  ∀ d α β x y E x' E' y₁ u u' E₁ E₁' (Γ : FlipCondition s.N ℂ), DenEqvCondition D D d α → a.subringInProof_3 x y E → a'.subringInProof_3 x' (algebraicIndependentEqZero α y) E' → C.SrcTgtCoreConditionToRData σ y y₁ u →
    C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero β y₁) u' → SrcSubMembershipConstSrcData u u' α β → expSym M (u M) u₀ → expSym M (u' M) huValue →
    b.subringInProof_3 ((σ'.comp x).comp ι.toRingHom) y₁ E₁ → b'.subringInProof_3 ((σ'.comp x').comp ι'.toRingHom) (algebraicIndependentEqZero β y₁) E₁' →
    E' * idealEqFinrank α = Γ * E → E₁' * idealEqFinrank β = Γ.map σ * E₁
structure IntermediateFieldLiftCoprimeData {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)) (c : MatrixMvPolynomialCondition D.n ℝ) (δ : FlipCondition D.n ℚ) : Prop
    extends EtaleCoordinatesSubringSubtypeData C s v H 𝒢 δ 𝒜 Φ where
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → DenEqvCondition D D d α → a.subringInProof_3 x (algebraicIndependentEqZero α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  mvPolynomialDistinct_4 : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → AddSubgroupMonoEqZeroOfNegEqZeroOf (Φ a φ) → Nat.Coprime d p → DenEqvCondition D D d β → a.subringInProof_3 x (algebraicIndependentEqZero β c) E →
    ∃ γ ∈ D.subMembership 3, ∃ β', DenEqvCondition D D d β' ∧ δ * isAlgebraicIff γ.1 * β = β' * δ ∧ ChartFrameTransition a a p φ (Φ a φ) (δ * isAlgebraicIff γ.1) x (algebraicIndependentEqZero β c)
  inr : NonunitsCondition v C s H 𝒜 Φ
  sg : subringMvPolynomial v C s 𝒜
  subringCondition_16 : SubringCondition_34 v C s 𝒜
  tg : GeneralPositionCountCondition 𝒜
  idealEqP : CoprimeSubringCondition 𝒜
def ContainsSpecialLinearIntermediate_3 (S : EvenAevalIdentityValuationData) : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), s.L = H.L ∧ ChevalleyGroups.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ placeMax (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : valuationSubringInProof p, (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, IntermediateFieldLiftCoprimeData v (S.C D) s H 𝒜 Φ 𝒢 c δ))

end PureShimura.matrixInProof_3
