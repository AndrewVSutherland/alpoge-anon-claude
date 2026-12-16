import P.PadicFrobeniusMethod.FrobeniusEigenvalues.GeneralPosition
import P.PureShimuraVarieties.HermitianSymmetricDomains.EigenspaceFlat

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open Matrix PureShimura.PadicFrobenius Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff SubfieldWittVectorCondition ValuationLamCondition dNotMemAdjoin)

def SubringDerivationMvPowerSeriesData (φ : ℂ → ℂ) (S : PowerSeries ℂ) : Prop :=
  AnalyticAt ℂ φ 0 ∧ ∀ n, PowerSeries.coeff n S = iteratedDeriv n φ 0 / n.factorial
section
variable {D : Dt} (s : submoduleInProof_7)
abbrev frameInProof (D : Dt) := Matrix (Fin s.s.N) (Fin D.n) ℂ
def matrixInProof_9 (E : frameInProof s D) (Z : MatrixMvPolynomialCondition s.s.N ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) : Prop := x ∈ D.X ∧ matrixInProof_3.Frame s.s x (ex s.H (-Z) * E)
def addSubgroupInProof (E : frameInProof s D) (Z : MatrixMvPolynomialCondition s.s.N ℂ) (w : ℂ → MatrixMvPolynomialCondition D.n ℝ) : Prop := ad s.H.L ℂ Z ^ 3 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), matrixInProof_9 s E (z • Z) (w z)
def dualNumber (Λ : ChevalleyGroups.LtImpl s.l) (E : frameInProof s D) : Set (MatrixMvPolynomialCondition D.n ℝ) := {x | ∃ Z, SubmoduleCondition s.H s.μ Λ Z ∧ matrixInProof_9 s E Z x}
def subalgebraInProof_8 (Λ : ChevalleyGroups.LtImpl s.l) (E : frameInProof s D) (S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop :=
  ∀ Z w, SubmoduleCondition s.H s.μ Λ Z → addSubgroupInProof s E Z w → ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S
def continuousLinearMapProj_3 (Λ : ChevalleyGroups.LtImpl s.l) : Set (MatrixMvPolynomialCondition s.s.N ℂ) := {a | ∀ i, a i ≠ 0 → s.H.wt i ∈ Λ}
def GeneralPositionMatrixCondition_2 (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) (Λ : ChevalleyGroups.LtImpl s.l) (E : frameInProof s D) : Prop :=
  GeneralPositionImpl D U t y ∧ matrixInProof_9 s E 0 y ∧ E.mulVec '' subInProof_11 D U t y = continuousLinearMapProj_3 s Λ
def matrixIdentity_10 (Λ : ChevalleyGroups.LtImpl s.l) : ℕ := Nat.card {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
end
def LieRingLieAlgebraCondition (Q : ∀ (D : Dt) (s : submoduleInProof_7), frameInProof s D → MatrixMvPolynomialCondition D.n ℝ → Prop) : Prop := ∀ D s E y, matrixInProof_9 s E 0 y → Q D s E y
def MatrixLieCondition_2 : Prop := LieRingLieAlgebraCondition fun D s E y => (∀ x, matrixInProof_9 s E 0 x → x = y) ∧ (∀ q, Lie.IsUnitCondition s.H.L q → AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q → matrixInProof_9 s (q * E) 0 y) ∧
  (∀ E', matrixInProof_9 s E' 0 y → ∃ q, Lie.IsUnitCondition s.H.L q ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q ∧ E' = q * E) ∧
  (∀ d α E', matrixInProof_3.DenEqvCondition D D d α → E' * matrixInProof_3.idealEqFinrank α = E → matrixInProof_9 s E' 0 (matrixInProof_3.algebraicIndependentEqZero α y)) ∧ ∀ Z, ad s.H.L ℂ Z ^ 3 = 0 → (∃ w, addSubgroupInProof s E Z w) ∧
    ∀ w, addSubgroupInProof s E Z w → AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 ∧ (fun z => w z - y) =O[𝓝 0] fun z => z
def MvPolynomialMatrixCondition_12 : Prop := LieRingLieAlgebraCondition fun D s E _ => ∀ V y₁, D.SubSubmoduleCondition V y₁ → ∃ T : Set (MvPolynomial (Fin s.s.N) ℂ), ∀ Z x,
  SubmoduleCondition s.H s.μ ⊤ Z → matrixInProof_9 s E Z x → (x ∈ D.submoduleSubmodule V y₁ ↔ ∀ P ∈ T, MvPolynomial.eval Z P = 0)
def PolynomialMvPowerSeriesCondition : Prop := LieRingLieAlgebraCondition fun D s E _ => ∀ Λ M U y₀, D.SubSubmoduleCondition U y₀ → subalgebraInProof_8 s Λ E (fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y₀)) →
  ∃ γ ∈ D.subMembership M, dualNumber s Λ E ⊆ arithmeticAction γ '' D.submoduleSubmodule U y₀
def SubalgebraFrameCondition : Prop := LieRingLieAlgebraCondition fun _ s E _ => ∀ Λ, ∀ q ∈ ChevalleyGroups.G s.H Λ ⊤, AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q → subalgebraInProof_8 s Λ (q * E) (dualNumber s Λ E)
def FrameSubmoduleSubmoduleCondition : Prop := ∀ (D : Dt) s U t y Λ (E : frameInProof s D), GeneralPositionMatrixCondition_2 s U t y Λ E → dualNumber s Λ E ⊆ D.submoduleSubmodule U y ∧ matrixIdentity_10 s Λ = D.minpolyIdentity U y ∧
  ∀ᶠ x in 𝓝[D.submoduleSubmodule U y] y, x ∈ dualNumber s Λ E

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}
def logHeightLeFinrank_2 (C : D.BaseBaseIsAlgebraicYData) (v : MatrixSubmoduleArithmeticAction p) (κ : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := v.ν (f y) / dNotMemAdjoin C v y ^ κ
def HsImpl (D : Dt) {p : ℕ} (j M : ℕ) (k : FlipCondition D.n (expAevalIdentity p)) : Set (FlipCondition D.n ℚ) := {α | matrixInProof_3.DenEqvCondition D D (p ^ j) α ∧ SubfieldCoprimeCondition M (matrixInProof_10 p α) k}
def MvPolynomialTotalDegreeCondition_11 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) p (v : MatrixSubmoduleArithmeticAction p) k M, mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k → 0 < M → 3 ∣ M →
  (∀ κ f, (SubfieldWittVectorCondition C v M κ f → D.subringInProof_4 M (k * κ) f) ∧ (D.subringInProof_4 M (k * κ) f → ∃ a : ℂ, a ≠ 0 ∧ SubfieldWittVectorCondition C v M κ (a • f))) ∧
  (∀ y ∈ D.X, ∃ (κ : ℕ) (g : MatrixMvPolynomialCondition D.n ℝ → ℂ), g y ≠ 0 ∧ ∀ a, SubfieldWittVectorCondition C v M κ fun x => g x * C.θ M x a) ∧
  (∀ S, AdelicGaloisAction.submoduleResidueField D M S → ∀ y ∈ D.X, y ∉ S → ∃ κ f, SubfieldWittVectorCondition C v M κ f ∧ f y ≠ 0 ∧ ∀ x ∈ S, f x = 0) ∧
  ∀ (w : matrixInProof_3.valuationSubringInProof p) κ f i, (∀ x, x ∈ w.V ↔ v.ν x ≤ 1) → SubfieldWittVectorCondition C v M κ f → matrixInProof_3.Bd w C M i fun x => f x / C.θ 3 x i ^ κ
def TopMvPolynomialCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) k M κ f i, Top.CastAddCondition D → mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k → 0 < M → 3 ∣ M → D.subringInProof_4 M (k * κ) f →
  ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → ∃ (n : ℕ) (g : Bool → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ x ∈ D.X, f x * C.θ 3 x i ^ n = g true x - g false x) ∧
    ∀ b, D.subringInProof_4 M (k * (κ + n)) (g b) ∧ ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ),
      (∀ x ∈ D.X, C.θ 3 x i ≠ 0 → P.eval₂ (MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i x)) (g b x / C.θ 3 x i ^ (κ + n)) = 0) ∧
      P.derivative.eval₂ (MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i y)) (g b y / C.θ 3 y i ^ (κ + n)) ≠ 0
def MatrixSubMembershipCondition : Prop := ∀ (D : Dt) (d M : ℕ), 0 < M → (∃ T : Finset (FlipCondition D.n ℚ), ∀ α, matrixInProof_3.DenEqvCondition D D d α → ∃ β ∈ T, ∃ γ ∈ D.subMembership M,
    α = algebraMapIffMul γ * β) ∧ ∀ (p j : ℕ) (k : FlipCondition D.n (expAevalIdentity p)), M.Coprime p → ∃ T : Finset (FlipCondition D.n ℚ), T.card ≤ p ^ (2 * j * D.n ^ 2) ∧
    ↑T ⊆ HsImpl D j M k ∧ ∀ α ∈ HsImpl D j M k, ∃! β, β ∈ T ∧ ∃ γ ∈ D.subMembership M, α = algebraMapIffMul γ * β
def UpdateFielCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (p : ℕ) [Fact p.Prime] (v : MatrixSubmoduleArithmeticAction p) j a M κ f (k : FlipCondition D.n (expAevalIdentity p)), subringInProof p M → CoeffWeightedHomogeneousComponent C v j a →
  SubfieldWittVectorCondition C v M κ f → (HsImpl D j M k).Nonempty →
  ∃ (n : ℕ) (Ψ : MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < n ∧ n ≤ p ^ (2 * j * D.n ^ 2) ∧ SubfieldWittVectorCondition C v M (n * κ) Ψ ∧ ∀ y ∈ D.X,
    (∀ β ∈ HsImpl D j M k, logHeightLeFinrank_2 C v (n * κ) Ψ y ≤ logHeightLeFinrank_2 C v κ f (matrixInProof_3.algebraicIndependentEqZero β y) ∧ ∀ m, ValuationLamCondition D f (matrixInProof_3.algebraicIndependentEqZero β y) m → ValuationLamCondition D Ψ y m) ∧
    ∃ β ∈ HsImpl D j M k, logHeightLeFinrank_2 C v κ f (matrixInProof_3.algebraicIndependentEqZero β y) ^ n ≤ p ^ ((a + 1) * κ * n) * logHeightLeFinrank_2 C v (n * κ) Ψ y
def PowerSeriesCondition_3 : Prop := MvPolynomialTotalDegreeCondition_11 → MatrixSubMembershipCondition → ValuationSubringIsHomogeneous_4

def SubMatrixRelEqCases (s : submoduleInProof_7) {m : ℕ} {R A : Type} [CommRing R] [CommRing A] (t : Fin m → R) (B : Fin m → MatrixMvPolynomialCondition s.s.N R)
    (ψ : R →+* PowerSeries A) (Z : MatrixMvPolynomialCondition s.s.N A) : Prop := ∃ Y : FlipCondition s.s.N (PowerSeries A),
  Y.map PowerSeries.constantCoeff = 1 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y * ex s.H fun i => .X * .C (Z i)) ∧
    Y.map PowerSeries.derivativeFun = ad s.H.L _ (∑ j, (ψ (t j)).derivativeFun • fun c => ψ (B j c)) * Y
def SubmoduleMatrixCondition_12 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (s : submoduleInProof_7) K N (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) (ψ ψ' : g.R →+* PowerSeries ℂ) Z,
  (∀ r, (ψ r).constantCoeff = (ψ' r).constantCoeff) → (∀ a, ψ (g.o a) = ψ' (g.o a)) → SubMatrixRelEqCases s g.t g.A ψ Z → SubMatrixRelEqCases s g.t g.A ψ' Z → ψ = ψ'
def SubmoduleMatrixCondition_11 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (s : submoduleInProof_7) K N (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) x y E Z w, g.subringInProof_3 x y E → addSubgroupInProof s E Z w →
  ∃ ψ : g.R →+* PowerSeries ℂ, (∀ r, (ψ r).constantCoeff = x r) ∧ (∀ a, ψ (g.o a) = .C (x (g.o a))) ∧ SubMatrixRelEqCases s g.t g.A ψ Z ∧
    ∀ j, SubringDerivationMvPowerSeriesData (fun z => SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) g.i (w z) j) (ψ (g.f j))
def PowerSeriesConstantCoeffCondition_3 : Prop := CharZeroCondition_3 fun {p} e _ => ∀ (R : Type) [CommRing R] (a : HasDerivAtCondition e.s.N e.s.m R) (x : R →+* e.w.V) (Z : MatrixMvPolynomialCondition e.s.N e.w.V),
  a.SubringLamCondition p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ SubMatrixRelEqCases e.tosubmoduleInProof_7 a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, PrimrecPrimrecRelCondition e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
def LocMvPowerSeriesCondition : Prop := ∀ p (e : Loc p) (m : ℕ), (∀ τ : Fin m → e.w.V, (∀ i, e.v.ν (τ i).1 < 1) →
    ∃! ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ∀ i, ev (.X i) = τ i) ∧
  (∀ hMap_304 : MvPowerSeries (Fin m) e.W →+* e.w.V, (∀ x, hMap_304 (.C x) = e.ι x) →
    ∃ ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ev.toRingHom.comp (MvPowerSeries.map e.ι) = hMap_304) ∧
  ∀ (G : MvPowerSeries (Fin m) e.w.V) (ev evalEqZero_5 : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V) (A ρ : ℝ) (B : ℕ), 0 < B →
    (p : ℝ)⁻¹ ^ B ≤ ρ → ρ < 1 → (∀ i, e.v.ν (evalEqZero_5 (.X i) - ev (.X i)).1 ≤ ρ) → (∀ powerSeries_74 : _ →ₐ[e.w.V] e.w.V,
      (∀ i, e.v.ν (powerSeries_74 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → e.v.ν (powerSeries_74 G).1 ≤ p ^ (-A)) → e.v.ν (evalEqZero_5 G).1 ≤ ρ ^ (A / B)

variable [Fact p.Prime] {e : padicAlgCl D C p}
def subsemiringMvPolynomial (M : ℕ) (k : FlipCondition D.n (expAevalIdentity p)) (P : Pt e) (y : MatrixMvPolynomialCondition D.n ℝ) (E : subringInProof_4 e) : Prop :=
  k ∈ existsSingle D p 3 ∧ ∃ a ∈ existsSingle D p M, PadicFrobenius.Eq P ⟨y, a * k, E⟩
def KInProof (P : Pt e) (h : FlipCondition e.s.N ℂ) : Prop := IsUnit h ∧ ∃ c x, ∃ k : FlipCondition e.s.N e.w.V, Lie.IsUnitCondition e.H.L k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k ∧
  RelativeInequalityAt P c x (h * k.map e.w.V.subtype)
def ElimInrCondition_2 (P : Pt e) (h : FlipCondition e.s.N ℂ) (Z : MatrixMvPolynomialCondition e.s.N ℂ) (Q : Pt e) : Prop := subringInProof_13 P Q ∧ matrixInProof_9 e.tosubmoduleInProof_7 (h⁻¹ * Q.E) Z Q.y
variable (e) in
def subringInProof_5 (B : ℕ) (Z : MatrixMvPolynomialCondition e.s.N ℂ) : Prop := ad e.H.L ℂ Z ^ 3 = 0 ∧ ∀ i, e.v.ν (Z i) ≤ (p : ℝ)⁻¹ ^ B
def MatrixPosDefCondition_3 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => (∀ P : Pt e, P.SubringLamCondition → ∃ k y E, ∀ M, subsemiringMvPolynomial M k P y E) ∧
  (∀ M k (P : Pt e) y E, subringInProof p M → subsemiringMvPolynomial M k P y E →
    (∀ y' E', subsemiringMvPolynomial M k P y' E' ↔ ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y ∧ E' * matrixInProof_3.idealEqFinrank (algebraMapIffMul γ) = E) ∧
    (∀ Q, KillingFormToSubmoduleCondition P Q → Q.SubringLamCondition → ∃ y' E', subsemiringMvPolynomial M k Q y' E') ∧ ∀ j Q k' y' E', SubgroupEquivSubmoduleCondition (p ^ j) P Q → subsemiringMvPolynomial M k' Q y' E' →
      ∃ α ∈ HsImpl D j M (k' * k⁻¹), y' = matrixInProof_3.algebraicIndependentEqZero α y ∧ E' * matrixInProof_3.idealEqFinrank α = E) ∧
  ∀ (P : Pt e) h, KInProof P h → (∀ M k y E, subsemiringMvPolynomial M k P y E → matrixInProof_9 e.tosubmoduleInProof_7 (h⁻¹ * E) 0 y) ∧ ∀ Z, subringInProof_5 e 1 Z →
    (∃ Q, ElimInrCondition_2 P h Z Q) ∧ ∀ Q, ElimInrCondition_2 P h Z Q → KInProof Q (h * ex e.H Z) ∧ ∀ Q', ElimInrCondition_2 P h Z Q' → PadicFrobenius.Eq Q Q'
def OneCardCondition_2 : Prop := SubgroupTopCondition_2 fun {_ C p _} e _ => ∀ M k (P : Pt e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), subringInProof p M →
  RelativeInequalityAt P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, matrixInProof_3.OverSpecOpensData c i f₀ → ∀ κ f, SubfieldWittVectorCondition C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, KillingFormToSubmoduleCondition P Q →
      RelativeInequalityAt Q c (ev.toRingHom.comp F) h' → subsemiringMvPolynomial M k Q y E → matrixInProof_3.HasDerivAtCondition e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def ElimIsHomogeneousCondition : Prop := SubgroupTopCondition_2 fun {_ C p _} e _ => ∀ M k (P : Pt e) h y E Z w, subringInProof p M → KInProof P h → subsemiringMvPolynomial M k P y E → subringInProof_5 e 1 Z →
  addSubgroupInProof e.tosubmoduleInProof_7 (h⁻¹ * E) Z w → ∃ i, matrixInProof_3.HasDerivAtCondition e.w C i y ∧ ∀ κ f, SubfieldWittVectorCondition C e.v M κ f → ∃ S : PowerSeries e.w.V,
    SubringDerivationMvPowerSeriesData (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      ElimInrCondition_2 P h ((ev .X).1 • Z) Q → subsemiringMvPolynomial M k Q y' E' → matrixInProof_3.HasDerivAtCondition e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def YUConditionCondition : Prop := PadicFrobenius.SubmoduleIsHomogeneousCondition → SubringFinrankIdentityCondition → MatrixLiftCondition_2 → MatrixLieCondition_2 → MvPolynomialTotalDegreeCondition_11 → TopMvPolynomialCondition → SubmoduleMatrixCondition_12 → SubmoduleMatrixCondition_11 → PowerSeriesConstantCoeffCondition_3 → LocMvPowerSeriesCondition → MatrixPosDefCondition_3 → OneCardCondition_2 → ElimIsHomogeneousCondition
def SubringCondition_18 : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => ∀ Λ (P : Pt e) (Δ : ValuationAlgebraMapNatTraceDualData Λ P), (KInProof P (e.C Δ.h) → ∃ ev, Δ.subringInProof_3 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.subringInProof_3 ρ U ev g → KInProof U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, subringInProof_5 e 1 Z → ElimInrCondition_2 U g Z Q → Z ∈ continuousLinearMapProj_3 e.tosubmoduleInProof_7 Λ →
    ∃ evalEqZero_5 g', Δ.subringInProof_3 ρ Q evalEqZero_5 g') ∧ ∀ (B : ℕ) (evalEqZero_5 : _ →+* e.w.V), 0 < B → (∀ x, evalEqZero_5 (.C x) = e.ι x) →
      (∀ i, e.v.ν (evalEqZero_5 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', SubmoduleCondition e.H e.μ Λ Z ∧ subringInProof_5 e B Z ∧ ElimInrCondition_2 U g Z Q ∧ Δ.subringInProof_3 ρ Q evalEqZero_5 g')
def SubringSubgroupZModCondition_4 : Prop := SubgroupTopCondition_2 fun {D C p _} e _ => ∀ M k Λ (P : Pt e) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) ρ U ev g y E U' evalEqZero_5 g' y' E', subringInProof p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.subringInProof_3 ρ U ev g → subsemiringMvPolynomial M k U y E → Δ.subringInProof_3 ρ U' evalEqZero_5 g' → subsemiringMvPolynomial M k U' y' E' →
  (∀ S, AdelicGaloisAction.submoduleResidueField D M S → subalgebraInProof_8 e.tosubmoduleInProof_7 Λ (g⁻¹ * E) S → subalgebraInProof_8 e.tosubmoduleInProof_7 Λ (g'⁻¹ * E') S) ∧ ∀ κ f, SubfieldWittVectorCondition C e.v M κ f →
    (∀ m, ValuationLamCondition D f y m → logHeightLeFinrank_2 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, SubmoduleCondition e.H e.μ Λ Z → subringInProof_5 e B Z →
      ElimInrCondition_2 U g Z Q → subsemiringMvPolynomial M k Q x F → logHeightLeFinrank_2 C e.v κ f x ≤ p ^ (-A)) → logHeightLeFinrank_2 C e.v κ f y' ≤ ρ ^ (A / B)
def SubringConditionSubringCondition : Prop := PadicFrobenius.SubmoduleIsHomogeneousCondition → MatrixLieCondition_2 → MvPolynomialTotalDegreeCondition_11 → LocMvPowerSeriesCondition → MatrixPosDefCondition_3 → OneCardCondition_2 → ElimIsHomogeneousCondition → SubringCondition_18 → SubringSubgroupZModCondition_4
def SubringMatrixCondition_9 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : Pt e) h h' y E y' E' d α Z x F x' F', subringInProof p M → KInProof U h → KInProof U' h' →
  subsemiringMvPolynomial M k U y E → subsemiringMvPolynomial M k' U' y' E' → matrixInProof_3.DenEqvCondition D D d α → y' = matrixInProof_3.algebraicIndependentEqZero α y → E' * matrixInProof_3.idealEqFinrank α = E → subringInProof_5 e 2 Z → subringInProof_5 e 2 ((h'⁻¹ * h) *ᵥ Z) →
  ElimInrCondition_2 U h Z Q → ElimInrCondition_2 U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → subsemiringMvPolynomial M k Q x F → subsemiringMvPolynomial M k' Q' x' F' →
    ∃ γ ∈ D.subMembership M, ∃ γ' ∈ D.subMembership M, x' = arithmeticAction γ' (matrixInProof_3.algebraicIndependentEqZero α (arithmeticAction γ x))
def SubringCondition_19 : Prop := MatrixLieCondition_2 → MvPolynomialTotalDegreeCondition_11 → LocMvPowerSeriesCondition → MatrixPosDefCondition_3 → ElimIsHomogeneousCondition → SubringMatrixCondition_9
def SubringCondition_27 : Prop := SubgroupTopCondition_2 fun {D C p _} e c => ∀ M k k' Λ (P P' : Pt e) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (Δ' : ValuationAlgebraMapNatTraceDualData Λ P') (r j a : ℕ) A U U' A' hMap_296 hMap_303 hResidual
  subringInProof_518 g₁ g₂ g₃ g₄ y E y' E', subringInProof p M → 0 < r → CoeffWeightedHomogeneousComponent C e.v j a → Δ.subringInProof_3 (p ^ (-1 / r : ℝ)) A hMap_296 g₁ → Δ.subringInProof_3 (p ^ (-1 / r : ℝ)) U hMap_303 g₂ →
  Δ'.subringInProof_3 (p ^ (-1 / r : ℝ)) U' hResidual g₃ → Δ'.subringInProof_3 (p ^ (-1 / r : ℝ)) A' subringInProof_518 g₄ → SubgroupEquivSubmoduleCondition (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → subsemiringMvPolynomial M k A y E → subsemiringMvPolynomial M k' A' y' E' → ∀ κ f m, SubfieldWittVectorCondition C e.v M κ f → ValuationLamCondition D f y m →
    ∃ β ∈ HsImpl D j M (k * k'⁻¹), logHeightLeFinrank_2 C e.v κ f (matrixInProof_3.algebraicIndependentEqZero β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def SubringConditionPrimeCondition : Prop := PadicFrobenius.SubmoduleIsHomogeneousCondition → MatrixLieCondition_2 → UpdateFielCondition → MatrixPosDefCondition_3 → SubringCondition_18 → SubringSubgroupZModCondition_4 → SubringMatrixCondition_9 → SubringCondition_27
def PrimeExistsSingleCondition : Prop := ∀ (D : Dt) (p : ℕ) [Fact p.Prime] U t y j z, ∀ k ∈ existsSingle D p 3, 3 < p → GeneralPositionImpl D U t y →
  (∀ M, subringInProof p M → ∃ x ∈ D.submoduleSubmodule U y, ∃ β ∈ HsImpl D j M k, z = matrixInProof_3.algebraicIndependentEqZero β x) →
  ∃ x ∈ D.submoduleSubmodule U y, ∃ (w : ℕ → memPts D.n), ∃ β₀ ∈ HsImpl D j 3 k, z = matrixInProof_3.algebraicIndependentEqZero β₀ x ∧ subfieldInProof_3 (fun M => (w M).1) (k⁻¹ * matrixInProof_10 p β₀) ∧
    ∀ M, subringInProof p M → (w M ∈ D.subMembership 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, isAlgebraicIff (w M).1 *ᵥ a ∈ U) ∧
      ∃ β ∈ HsImpl D j M k, z = matrixInProof_3.algebraicIndependentEqZero β (arithmeticAction (w M) x)
def SubringConditionCondition_2 : Prop := PadicFrobenius.SubmoduleIsHomogeneousCondition → SubsemiringDepCondition → SubringFinrankIdentityCondition → MatrixLieCondition_2 → PolynomialMvPowerSeriesCondition → SubalgebraFrameCondition → FrameSubmoduleSubmoduleCondition → UpdateFielCondition → MatrixPosDefCondition_3 → SubringCondition_18 → SubringSubgroupZModCondition_4 → SubringCondition_27 → PrimeExistsSingleCondition → BasisIntermediateFieldCondition

end PureShimura.PowerSeriesExpansions
