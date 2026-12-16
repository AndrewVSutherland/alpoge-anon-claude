import P.PadicFrobeniusMethod.LocalFrobeniusData.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt MvPolynomial

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p) {M : ℕ} (N : ℕ) (a a' : matrixInProof_3.EtaleCoordinates e.w C e.s M)
  (κ : FlipCondition D.n (expAevalIdentity p)) {A : Type} [CommRing A] (j : e.W →+* A)
abbrev ValuationSubmonoidCondition := MvPolynomial (a.R ⊕ a'.R ⊕ Fin e.s.N × Fin e.s.N) e.W
def val (x : a.R →+* A) (x' : a'.R →+* A) (Γ : FlipCondition e.s.N A) (f : ValuationSubmonoidCondition e a a') : A :=
  eval₂ j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2)) f
def ConstVarSaturationData (α : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V) (Γ : FlipCondition e.s.N e.w.V) : Prop :=
  matrixInProof_3.DenEqvCondition D D (p ^ (2 * N)) α ∧ SubfieldCoprimeCondition M (matrixInProof_10 p α) κ ∧ ∃ E E', a.subringInProof_3 x y E ∧ a'.subringInProof_3 x' (matrixInProof_3.algebraicIndependentEqZero α y) E' ∧
    (p : ℂ) ^ (2 * N) • (E' * matrixInProof_3.idealEqFinrank α) = Γ.map e.w.V.subtype * E
def HsInProof (x : a.R →+* A) (x' : a'.R →+* A) (Γ : FlipCondition e.s.N A) : Prop :=
  ∀ f, (∀ α y ξ finiteIndexInProof Γ', ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ' → val e a a' e.ι ξ finiteIndexInProof Γ' f = 0) → val e a a' j x x' Γ f = 0
def SingleLieSubalgebraCases (α : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ d β β' τ h, Nat.Coprime d p ∧ matrixInProof_3.DenEqvCondition D D d β ∧ matrixInProof_3.DenEqvCondition D D d β' ∧
  y = matrixInProof_3.algebraicIndependentEqZero β D.y₀ ∧ matrixInProof_3.DimFinrankCondition e.w e.𝔱 3 h τ ∧ matrixInProof_3.DenEqvCondition D D (p ^ N) τ ∧ h ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 e.𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ))) ∧
  (∀ x, (∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) ∧ α * β = β' * (τ * e.δ ^ N)
def matrixPowerSeries (x : a.R →+* A) (x' : a'.R →+* A) (Γ : FlipCondition e.s.N A) : Prop := ∀ (i : ℕ) f, (∀ α y ξ finiteIndexInProof Γ', SingleLieSubalgebraCases e N α y →
  ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ' → (p : e.w.V) ^ i ∣ val e a a' e.ι ξ finiteIndexInProof Γ' f) → (p : A) ^ i ∣ val e a a' j x x' Γ f
def ExpExpSymCondition (φ : A →+* A) : Prop := IsRegularIsAdicCompleteCondition p A ∧ Lift p φ ∧ φ.comp j = j.comp e.toRingHomSubtype ∧ (Ideal.span {(p : A)}).IsMaximal
def PrImpl (x : a.R →+* A) : Prop := ∃ ξ y E, a.subringInProof_3 ξ y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w, e.ι w = ξ c ∧ x c = j w
def MatrixLiftCondition (φ : A →+* A) (x : a.R →+* A) (G : FlipCondition e.s.N A) : Prop := ∃ φ₀, matrixInProof_3.Lift a φ₀ ∧ repEqZero p e.H (e.subMemSubmodule a φ₀) φ x G
def submonoidCharZero {n : ℕ} (φ : A →+* A) (G : FlipCondition n A) : ℕ → FlipCondition n A
  | 0 => 1
  | N + 1 => (submonoidCharZero φ G N).map φ * G
def submonoidInProof_4 (Γ₀ : FlipCondition e.s.N A) : Prop := ∀ (F : Type) [Field F] [CharZero F] (f : A →+* F),
  ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring F), Γ₀.map f = (p : F) ^ N • g
def baseVarInProof {k : Type} [Field k] (ρ : A →+* LaurentSeries k) {R : Type} [CommRing R] (x : R →+* A) : Prop :=
  ∀ f, ρ (x f) ∈ (algebraMap (PowerSeries k) (LaurentSeries k)).range
def SubmonoidEndCondition (Q : ∀ {M : ℕ} (_ : matrixInProof_3.EtaleCoordinates e.w C e.s M) (O : Type) [CommRing O], (e.W →+* O) → (O →+* O) → Prop) : Prop :=
  ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ (O : Type) [CommRing O] j φ, ExpExpSymCondition e j φ → Q a O j φ
structure InjectiveInlCondition : Prop where
  intermediateFieldEqTrdeg : SubmonoidEndCondition e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k) N x G G' Γ₀,
    Function.Surjective ρ → ρ p = 0 → PrImpl e a j x → baseVarInProof ρ x → MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) →
    submoduleInProof_38 p e.H e.μ ⊤ G' → IsUnit (coeffEqSum e.H e.μ G') → submonoidInProof_4 e N Γ₀ → CommuteIsHomogeneousCondition φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ existsSingle D p 3, ∃ x' g G₂, baseVarInProof ρ x' ∧ Lie.IsUnitCondition e.H.L g ∧
      matrixPowerSeries e N a a' κ j x x' (g * (Γ₀.map (φ ^ N : O →+* O) * submonoidCharZero φ G N)) ∧ MatrixLiftCondition e a' φ x' G₂ ∧
      CommuteIsHomogeneousCondition φ (G'.map (φ ^ N : O →+* O)) G₂ g
  aevalIdentity : SubmonoidEndCondition e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ existsSingle D p 3, ∀ κ₂ ∈ existsSingle D p 3,
    ∀ x₁ x₂ Γ (g : FlipCondition e.s.N O), MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) → IsUnit g → matrixPowerSeries e N a a₁ κ₁ j x x₁ Γ →
      matrixPowerSeries e N a a₂ κ₂ j x x₂ (g * Γ) → matrixPowerSeries e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
  toEToP : SubmonoidEndCondition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ existsSingle D p 3, ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → MatrixLiftCondition e a φ' x G → MatrixLiftCondition e a' φ' x' G' → IsUnit (coeffEqSum e.H e.μ G) →
    CommuteIsHomogeneousCondition φ' G G' Γ → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ → matrixPowerSeries e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → matrixPowerSeries e N a a' κ (PowerSeries.C.comp j) x x' Γ
  alg : SubmonoidEndCondition e fun {M} a O _ j _ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ x x' Γ, HsInProof e N a a' κ j x x' Γ →
    (∀ i, IsAlgebraic ↥(x.range ⊔ j.range) (x' (a'.t i))) ∧ ∀ i i', IsAlgebraic ↥(x.range ⊔ j.range) (Γ i i')
  proveClosedDistanceConstraints : ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M), ∀ N κ ξ finiteIndexInProof Γ, HsInProof e N a a' κ e.ι ξ finiteIndexInProof Γ →
    ∃ α y, ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ
def RangeAlgebraMapCondition : Prop := SubgroupTopCondition_2 fun e _ => InjectiveInlCondition e

end PureShimura.PadicFrobenius
