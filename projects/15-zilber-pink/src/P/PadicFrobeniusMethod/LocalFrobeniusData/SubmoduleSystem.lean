import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesIsRegular
import P.PadicFrobeniusMethod.FrobeniusDeformations.RelativeInequalityAt
import P.PadicFrobeniusMethod.LocalFrobeniusData.OverSubringCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius Dt
open Lie (IsUnitCondition)
open matrixInProof_3 (EtaleCoordinates DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition)

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D 𝒞 p)
abbrev supportSup := PadEtaleLamMvPolynomialMvPowerData p e.W e.s.m
abbrev MvPolynomialTotalDegreeCondition (L : ℕ) := EtaleCoordinates e.w 𝒞 e.s L
abbrev submoduleSystemCoprime := FlipCondition e.s.N e.W
def PIntegralAutomorphism (D : Dt) (p : ℕ) (β : FlipCondition D.n ℚ) : Prop := ∃ d, Nat.Coprime d p ∧ DenEqvCondition D D d β
def padicIntDistinct {a b : Type} (g : Matrix a b e.W) : Matrix a b ℂ := g.map fun w => (e.ι w : ℂ)
def EvalMeasurableSetCondition : Set (FlipCondition e.s.N e.W) := {t | t ∈ ChevalleyGroups.T e.H ⊤ ∧ t.map e.toRingHomSubtype = t}
def artinLSeriesFilter (N : ℕ) (τ : FlipCondition D.n ℚ) : Prop := ∃ h, matrixInProof_3.DimFinrankCondition e.w e.𝔱 3 h τ ∧ DenEqvCondition D D (p ^ N) τ ∧
  h ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 e.𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ))) ∧ ∀ x, (∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0
structure Et (F : Matrix (Fin e.s.N) (Fin D.n) e.W) : Prop where
  fr : matrixInProof_3.Frame e.s D.y₀ (padicIntDistinct e F) ∧ F.map e.toRingHomSubtype = F ∧ ∀ a ∈ e.𝔱, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn e.H (padicIntDistinct e F *ᵥ comapIdentity (isAdicCompleteIdeal a))
  sec : ∃ S : Matrix (Fin D.n) (Fin e.s.N) e.W, F * S = 1 ∧ ∀ d α, DenEqvCondition D D d α → Commute (idealEqFinrank α) (padicIntDistinct e (S * F))
  withLpEqStar : ∀ L, ∀ a ∈ e.𝒜 L, ∀ x y E, a.subringInProof_3 x y E → ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), E = g * padicIntDistinct e F
  del : DenEqvCondition D D p e.δ ∧ DisjointRenamingCondition e.w D e.δ
  ty1 : ∀ N τ, artinLSeriesFilter e N τ → DisjointRenamingCondition e.w D τ ∧ ∃ ν, ∃ t ∈ EvalMeasurableSetCondition e, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧
    (p : ℂ) ^ (2 * N) • (padicIntDistinct e F * idealEqFinrank (τ * e.δ ^ N)) = padicIntDistinct e (t * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * F)
  ty2 : ∀ (N : ℕ) ν, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) → ∃ τ, ∃ t ∈ EvalMeasurableSetCondition e, artinLSeriesFilter e N τ ∧
    (p : ℂ) ^ (2 * N) • (padicIntDistinct e F * idealEqFinrank (τ * e.δ ^ N)) = padicIntDistinct e (t * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * F)
def SubmoduleMatrixCondition (E₀ : subringInProof_4 e) : Prop := (∃ F, ∃ t ∈ ChevalleyGroups.T e.H (⊤ : Subring ℂ), Et e F ∧ E₀ = t * padicIntDistinct e F) ∧ ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M),
  ∀ β ξ E, PIntegralAutomorphism D p β → a.subringInProof_3 ξ (algebraicIndependentEqZero β D.y₀) E → ∃ x, ∃ ε : submoduleSystemCoprime e, ξ = e.ι.comp x ∧ IsUnitCondition e.H.L ε ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε ∧ padicIntDistinct e ε * E * idealEqFinrank β = E₀ ∧
    ∀ G, MatrixLiftCondition e a e.toRingHomSubtype x G → CommuteIsHomogeneousCondition e.toRingHomSubtype G (derivationSubmodule p e.H e.μ e.W) ε
def SubmoduleSystemMatrixCondition (θ : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) (E : subringInProof_4 e) (l : Fin e.s.N → e.W) : Prop := PIntegralAutomorphism D p θ ∧ algebraicIndependentEqZero θ y = y ∧ matrixInProof_3.Frame e.s y E ∧
  E * idealEqFinrank θ = padicIntDistinct e (diagonal l) * E ∧ (∀ i j, e.H.wt i ≠ e.H.wt j → IsUnit (l i - l j)) ∧ (∀ i, e.H.wt i = 0 → l i = 1) ∧
  ∀ i, ∃ j, e.toRingHomSubtype (l i) = l j ∧ e.s.w i = e.s.w j
variable {e} {L L' : ℕ} (a : MvPolynomialTotalDegreeCondition e L) (N : ℕ) (a' : MvPolynomialTotalDegreeCondition e L) (κ : FlipCondition D.n (expAevalIdentity p)) (U : supportSup e)
def mulIdentity (x : a.R →+* U.S) : Prop := (∀ i, x (a.t i) = U.t i) ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E, a.subringInProof_3 (z.comp x) y E
def dualNumber {A : Type} [CommRing A] (b : MvPolynomialTotalDegreeCondition e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : FlipCondition e.s.N A) : Prop :=
  ∀ φ φ' d, MvPowerSeriesLiftCondition e.H (e.subMemSubmodule a φ) (e.subMemSubmodule b φ') d x x' Γ
def subgroupEquiv_3 {A : Type} [CommRing A] (b : MvPolynomialTotalDegreeCondition e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : FlipCondition e.s.N A) : Prop :=
  ∀ (B : Type) [CommRing B] φ (z : A →+* B) G G', IsRegularIsAdicCompleteCondition p B → Lift p φ → MatrixLiftCondition e a φ (z.comp x) G → MatrixLiftCondition e b φ (z.comp x') G' →
    CommuteIsHomogeneousCondition φ G G' (Γ.map z)
structure AddSubgroupDiffDifferentiableData (x : a.R →+* U.S) (x' : a'.R →+* U.S) (Γ : FlipCondition e.s.N U.S) : Prop where
  nb : mulIdentity a U x ∧ ∀ φ, matrixInProof_3.Lift a φ → IsUnit (coeffEqSum e.H e.μ ((e.Φ a φ).map x))
  totalDegreeIffEval : U.MvPolynomialIsHomogeneousCondition_2 {z | ∃ α y, SingleLieSubalgebraCases e N α y ∧ ConstVarSaturationData e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}
  fl : dualNumber a a' x x' Γ
def AddSubgroupMatrixWIdentityData (b : MvPolynomialTotalDegreeCondition e L') (β : FlipCondition D.n ℚ) (x : a.R →+* U.S) (x' : b.R →+* U.S) (c : FlipCondition e.s.N U.S) : Prop := IsUnitCondition e.H.L c ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ c ∧
  dualNumber a b x x' c ∧ subgroupEquiv_3 a b x x' c ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E E', a.subringInProof_3 (z.comp x) y E ∧
    b.subringInProof_3 (z.comp x') (algebraicIndependentEqZero β y) E' ∧ E' * idealEqFinrank β = (c.map fun f => (z f : ℂ)) * E
variable (e) in
def TwoFamGenSymData (α : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := matrixInProof_3.Eqv p 3 α 1 ∧ ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ a' ∈ e.𝒜 (3 * M), ∃ U x x' Γ,
  AddSubgroupDiffDifferentiableData a N a' (matrixInProof_10 p α) U x x' Γ ∧ ∃ z ∈ U.mvPowerSeries_2, ConstVarSaturationData e N a a' (matrixInProof_10 p α) α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))
abbrev subringMvPowerSeries_4 (φ : a.R →+* a.R) (k : ℕ) := subringInProof_21 p e.H e.μ e.toRingHomSubtype k (e.subMemSubmodule a φ) U
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : subringMvPowerSeries_4 a U φ k)
def submoduleSystemSubring (E₀ : subringInProof_4 e) (g : FlipCondition e.s.N e.W) : Set (U.S →+* e.W) := {z | z ∈ U.mvPowerSeries_2 ∧ ∃ β E, ∃ ε : submoduleSystemCoprime e, PIntegralAutomorphism D p β ∧
  a.subringInProof_3 ((e.ι.comp z).comp I.x) (algebraicIndependentEqZero β D.y₀) E ∧ padicIntDistinct e ε * E * idealEqFinrank β = E₀ ∧ affineHeightIdeal p k (I.e.map z) (g * ε)}
def submoduleInProof (E₀ : subringInProof_4 e) : Set (U.S →+* e.W) := {z | z ∈ U.mvPowerSeries_2 ∧ ∀ f, (∀ z' ∈ submoduleSystemSubring I E₀ 1, (p : e.W) ∣ z' f) → (p : e.W) ∣ z f}
def submoduleInProof_7 (n : FlipCondition e.s.N e.W) (V : supportSup e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (g : FlipCondition e.s.N V.S) : Prop := a' ∈ e.𝒜 L ∧ κ ∈ existsSingle D p 3 ∧
  MvPolynomialIsHomogeneousCondition U V π ∧ IsUnitCondition e.H.L g ∧ AddSubgroupDiffDifferentiableData a N a' κ V (π.comp I.x) x' (g * n.map V.j * I.e.map π)
variable (e)
def PrimeMvPolynomialCondition_3 (Q : ∀ {L : ℕ}, MvPolynomialTotalDegreeCondition e L → Prop) : Prop := ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), Q a
def MatrixLiftCondition_4 (k : ℕ) (Q : ∀ {L : ℕ} {a : MvPolynomialTotalDegreeCondition e L} {U : supportSup e} {φ : a.R →+* a.R}, subringMvPowerSeries_4 a U φ k → Prop) : Prop :=
  PrimeMvPolynomialCondition_3 e fun a => ∀ U φ (I : subringMvPowerSeries_4 a U φ k), matrixInProof_3.Lift a φ → mulIdentity a U I.x → Q I
def HsImpl (k : ℕ) (E₀ : subringInProof_4 e) : Set (FlipCondition e.s.N e.W) := {g | g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype ∧ MatrixLiftCondition_4 e k fun I => submoduleSystemSubring I E₀ g ⊆ submoduleInProof I E₀}

def MatrixRangeCondition_3 : Prop := SubgroupTopCondition_2 fun {D _ _ _} e _ => matrixInProof_3.CoprimeSubmoduleSubmoduleCondition e.𝒜 e.r 3 D.y₀ e.𝔱
def MatrixRangeCondition : Prop := SubgroupTopCondition_2 fun e _ => matrixInProof_3.OverSubringCondition e.𝒜
def mulIdentityEqMatrix : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), IsRegularIsAdicCompleteCondition p A → (idealValuationSubring p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, mulIdentity a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (idealValuationSubring p A) A → PrImpl e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, mulIdentity a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (idealValuationSubring p A) A → (idealValuationSubring p A).IsPrime →
      PrImpl e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ matrixInProof_3.ValuationPrimesFinrankCondition D.y₀ e.𝔱 T → ∀ z ∈ U.mvPowerSeries_2, ∀ y ∈ D.submoduleSubmodule T D.y₀, ∀ E f, a.subringInProof_3 ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.subringInProof_3 (z'.comp x) (algebraicIndependentEqZero α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, matrixInProof_3.Lift a φ → IsUnit (coeffEqSum e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : supportSup e) (I : subringMvPowerSeries_4 a J φ k), ∃ π, InjectiveRangeCondition_2 I π x
def SubmoduleAdjoinCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => PrimeMvPolynomialCondition_3 e fun b => (∀ η g β U x, PIntegralAutomorphism D p β → Over a b η g β → mulIdentity a U x →
    EtaleIdealCondition p η ∧ AddSubgroupMatrixWIdentityData a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : supportSup e) x x' y E E', ∀ z ∈ U.mvPowerSeries_2, ∀ z' ∈ V.mvPowerSeries_2, PIntegralAutomorphism D p β → mulIdentity a U x → mulIdentity b V x' →
  a.subringInProof_3 ((e.ι.comp z).comp x) y E → b.subringInProof_3 ((e.ι.comp z').comp x') (algebraicIndependentEqZero β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : supportSup e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.mvPowerSeries_2, Over c a η g 1 ∧ Over c b η' g' β ∧ MvPolynomialIsHomogeneousCondition U T π ∧
      T.TrdegOverCondition ∧ ρ.comp V.j = T.j ∧ EtaleIdealCondition p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ EtaleIdealCondition p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.subringInProof_3 ((e.ι.comp w).comp x₁) y E₁
def FiniteIndexCondition : Prop := SubgroupTopCondition_2 fun {D 𝒞 _ _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ finiteIndexInProof Γ, (HsInProof e N a a' κ e.ι ξ finiteIndexInProof Γ → ∃ α y, ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', DisjointRenamingCondition e.w D α →
    ConstVarSaturationData e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ finiteIndexInProof Γ f = 0) →
      ∃ α y, DisjointRenamingCondition e.w D α ∧ ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, HsInProof e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), matrixInProof_3.OverSpecOpensData a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def PolynomialMvPowerSeriesCondition : Prop := SubgroupTopCondition_2 fun e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* PadicFrobenius.SubmoduleSystemMatrixCondition e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ → dualNumber a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  ConstVarSaturationData e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0

def ElimInrBindCondition : Prop := SubgroupTopCondition_2 fun e _ => ∃ F, Et e F
def SubmoduleSystemLogBoundCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ F, Et e F → (∀ k, ∀ t ∈ EvalMeasurableSetCondition e, ∃ θ, ∃ t' ∈ EvalMeasurableSetCondition e, PIntegralAutomorphism D p θ ∧ algebraicIndependentEqZero θ D.y₀ = D.y₀ ∧
  padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (t' * F) ∧ affineHeightIdeal p k t' t) ∧ ∃ θ l, SubmoduleSystemMatrixCondition e θ D.y₀ (padicIntDistinct e F) l ∧ ∀ i, e.toRingHomSubtype (l i) = l i
def logBound_19 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ F, Et e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : submoduleSystemCoprime e, ∃ y ∈ D.submoduleSubmodule T D.y₀,
  ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), matrixInProof_3.ValuationPrimesFinrankCondition D.y₀ e.𝔱 T ∧ subalgebraValuationSubring e.H π i ∧ SubmoduleSystemMatrixCondition e θ' y (g * padicIntDistinct e F) l ∧
    (∃ j, subalgebraValuationSubring e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), mvPolynomialInProof_23 e.H π i ν → e.toRingHomSubtype u = u → ∃ θ, ∃ t ∈ EvalMeasurableSetCondition e, PIntegralAutomorphism D p θ ∧
      padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (t * F) ∧ affineHeightIdeal p 1 t (e.H.finrankEqSubmodule ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.submoduleSubmodule T D.y₀, algebraicIndependentEqZero θ x = x) ∧
      ∀ α, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 T α → Commute α θ
def SubringSubalgebraCondition_11 : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => ∀ θ y (E : subringInProof_4 e) l ξ, ∀ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), a.subringInProof_3 ξ y E → SubmoduleSystemMatrixCondition e θ y (g * E) l →
  ∃ x, ∃ ε : submoduleSystemCoprime e, ∃ t ∈ ChevalleyGroups.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ SubalgebraSubringCondition e.H ε ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε ∧ padicIntDistinct e ε = t * g ∧ ∀ G, MatrixLiftCondition e a e.toRingHomSubtype x G →
    ∃ u : submoduleSystemCoprime e, DerivationSubmoduleDiagonalCondition e.H (ChevalleyGroups.evalGt ⊤ e.μ) u ∧ CommuteIsHomogeneousCondition e.toRingHomSubtype G (derivationSubmodule p e.H e.μ e.W * u) ε ∧ diagonal (e.toRingHomSubtype ∘ l) * u = u * diagonal l
def LogHeightCondition : Prop := SubgroupTopCondition_2 fun e _ => ∃ E₀, SubmoduleMatrixCondition e E₀
def EvalConditionSubalgebraCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ k E₀, SubmoduleMatrixCondition e E₀ → (∀ g ∈ HsImpl e k E₀, ∀ g' ∈ HsImpl e k E₀, g * g' ∈ HsImpl e k E₀) ∧
  (∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, affineHeightIdeal p k g 1 ∨ g ∈ ChevalleyGroups.T e.H ⊤ → g ∈ HsImpl e k E₀) ∧ MatrixLiftCondition_4 e k fun {_ a _ _} I => ∀ z ∈ submoduleInProof I E₀, ∀ θ y E (c : submoduleSystemCoprime e),
    ∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, PIntegralAutomorphism D p θ → algebraicIndependentEqZero θ y = y → a.subringInProof_3 ((e.ι.comp z).comp I.x) y E → E * idealEqFinrank θ = padicIntDistinct e c * E →
      affineHeightIdeal p k (g * I.e.map z * c) (I.e.map z) → g ∈ HsImpl e k E₀
def MvPolynomialIsUnitCondition_2 : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => ∀ k E₀, 0 < k → SubmoduleMatrixCondition e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ HsImpl e k E₀, ∃ π : submoduleSystemCoprime e,
  subalgebraValuationSubring e.H π i ∧ (∀ ν (u : e.Wˣ), mvPolynomialInProof_23 e.H π i ν → e.toRingHomSubtype u = u → affineHeightIdeal p 1 (h * e.H.finrankEqSubmodule ν u) (e.H.finrankEqSubmodule ν u * h)) ∧ ∃ (x : e.W) (v : MatrixMvPolynomialCondition e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def EvalConditionCondition : Prop := SubgroupTopCondition_2 fun e _ => ∀ k E₀, SubmoduleMatrixCondition e E₀ → MatrixLiftCondition_4 e k fun {_ _ U _} I => ∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, U.MvPolynomialIsHomogeneousCondition_2 (submoduleSystemSubring I E₀ g)

def SubgroupEquivMatrixCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, AddSubgroupDiffDifferentiableData a N a' κ U x x' Γ →
  matrixPowerSeries e N a a' κ U.j x x' Γ ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ ∧ subgroupEquiv_3 a a' x x' Γ ∧
  (∀ φ, matrixInProof_3.Lift a' φ → IsUnit (coeffEqSum e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, DisjointRenamingCondition e.w D α ∧ ConstVarSaturationData e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, MvPolynomialIsHomogeneousCondition U V π → AddSubgroupDiffDifferentiableData a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.subMembership 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (matrixInProof_3.isAlgebraicIff γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (idealValuationSubring p A) A → ζ.comp η = z.comp x' → ∃ (V : supportSup e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      MvPolynomialIsHomogeneousCondition U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ AddSubgroupDiffDifferentiableData a N b (matrixInProof_10 p (matrixInProof_3.isAlgebraicIff γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def SubfieldSubringCondition : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {_ _ U _} I => U.TrdegOverCondition → ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∃ a' κ V π x' g, submoduleInProof_7 N a' κ I n V π x' g ∧ V.TrdegOverCondition
def SubringComapIdentityCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ N α y β β' α', TwoFamGenSymData e N α y → PIntegralAutomorphism D p β → PIntegralAutomorphism D p β' → α' * β = β' * α →
  DenEqvCondition D D (p ^ (2 * N)) α' → PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ finiteIndexInProof E E', a.subringInProof_3 ξ (algebraicIndependentEqZero β y) E → a'.subringInProof_3 finiteIndexInProof (algebraicIndependentEqZero α' (algebraicIndependentEqZero β y)) E' →
    ∃ U x x' Γ, AddSubgroupDiffDifferentiableData a N a' (matrixInProof_10 p α') U x x' Γ ∧ ∃ z ∈ U.mvPowerSeries_2, ξ = (e.ι.comp z).comp x ∧ finiteIndexInProof = (e.ι.comp z).comp x' ∧
      ConstVarSaturationData e N a a' (matrixInProof_10 p α') α' (algebraicIndependentEqZero β y) ξ finiteIndexInProof (Γ.map (e.ι.comp z))
def FinrankValuationConditionCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ N α, TwoFamGenSymData e N α D.y₀ → DisjointRenamingCondition e.w D α ∧ DenEqvCondition D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ DenEqvCondition D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def SubringPullCondition_2 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ N β, PIntegralAutomorphism D p β → (∀ α, SingleLieSubalgebraCases e N α (algebraicIndependentEqZero β D.y₀) → DenEqvCondition D D (p ^ (2 * N)) α → matrixInProof_3.Eqv p 3 α 1 →
    TwoFamGenSymData e N α (algebraicIndependentEqZero β D.y₀)) ∧ ∀ α α', TwoFamGenSymData e N α (algebraicIndependentEqZero β D.y₀) → TwoFamGenSymData e N α' (algebraicIndependentEqZero β D.y₀) → PrimeMvPolynomialCondition_3 e fun b => PrimeMvPolynomialCondition_3 e fun b' => ∀ ξ finiteIndexInProof (E E' : subringInProof_4 e)
      (g : FlipCondition e.s.N e.w.V), b.subringInProof_3 ξ (algebraicIndependentEqZero α (algebraicIndependentEqZero β D.y₀)) E → b'.subringInProof_3 finiteIndexInProof (algebraicIndependentEqZero α' (algebraicIndependentEqZero β D.y₀)) E' → IsUnit g →
      E' * idealEqFinrank α' = g.map e.w.V.subtype * E * idealEqFinrank α → ∃ γ ∈ D.subMembership 3, α' = matrixInProof_3.isAlgebraicIff γ.1 * α
def submoduleInProof_47 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ existsSingle D p 3, ∀ κ₂ ∈ existsSingle D p 3,
  ∀ (U : supportSup e) x x₁ x₂ (Γ g : FlipCondition e.s.N U.S), IsUnit g → AddSubgroupDiffDifferentiableData a N a₁ κ₁ U x x₁ Γ → AddSubgroupDiffDifferentiableData a N a₂ κ₂ U x x₂ (g * Γ) →
    matrixPowerSeries e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def PolynomialNatDegreeCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), IsRegularIsAdicCompleteCondition p A →
  ∀ κ ∈ existsSingle D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', matrixPowerSeries e 0 a b κ j x x' g → matrixInProof_3.OverSpecOpensData a i f → matrixInProof_3.OverSpecOpensData b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, matrixPowerSeries e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ SubfieldCoprimeCondition L κ 1
def DetCondition_2 : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => ∀ N k, MatrixLiftCondition_4 e k fun I => ∀ n a' κ V π x' g, submoduleInProof_7 N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), IsRegularIsAdicCompleteCondition p O → Function.Surjective ρ →
    RingHom.ker ρ = idealValuationSubring p O → baseVarInProof ρ (z.comp (π.comp I.x)) → ∃ (V' : supportSup e) (z' : V'.S →+* O), ∃ b π' y g', MvPolynomialIsHomogeneousCondition V V' π' ∧
      submoduleInProof_7 N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ baseVarInProof ρ (z'.comp y)
def IsOfFinAddOrderLinearIndependent : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, submoduleInProof_7 N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def NormedAddCommGroupNormedSpace_12 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ existsSingle D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) → matrixPowerSeries e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃ (V : supportSup e) (w : V.S →+* T), ∃ π y g, PrimeAlgebraicNumbersCondition p φ ψ i ∧
      submoduleInProof_7 N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
def SubmoduleConditionSubmoduleCondition_6 : Prop := SubringCountableCondition → MatrixLiftCondition_2 → PrimeLiftCondition → InjectiveCondition → PairCondition_5 → MvPolynomialSubringCondition_2 → DerivationConditionMCondition → IdealIsAdicCompleteCondition → PrimeMatrixCondition → ProdSymCondition → IsHausdorffCondition → IsIntegralComapCondition → IsAlgClosedLaurentSeriesCondition → SubringLiftCondition → SubmoduleCondition_11 → IsAlgClosedCharZeroCondition_4 → RingHomLiftCondition → mulIdentityEqMatrix → FiniteIndexCondition →
  SubgroupEquivMatrixCondition → submoduleInProof_47 → PolynomialNatDegreeCondition → DetCondition_2 → IsOfFinAddOrderLinearIndependent → NormedAddCommGroupNormedSpace_12 → RangeAlgebraMapCondition
def CoprimeCondition_8 : Prop := SubringCountableCondition → EtaleIsNoetherianRingCondition → IsHausdorffCondition → ValuationSubringCondition_2 → mulIdentityEqMatrix → SubmoduleAdjoinCondition → LogHeightCondition → MatrixOverCondition_2

end PureShimura.PadicEtaleCharts
