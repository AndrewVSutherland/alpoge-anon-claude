import P.PadicFrobeniusMethod.LocalFrobeniusData.SubmoduleSystem
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius Dt
open Lie (IsUnitCondition)
open matrixInProof_3 (EtaleCoordinates DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D 𝒞 p)
variable {e} {L L' : ℕ} (a : MvPolynomialTotalDegreeCondition e L) (N : ℕ) (a' : MvPolynomialTotalDegreeCondition e L) (κ : FlipCondition D.n (expAevalIdentity p)) (U : supportSup e)
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : subringMvPowerSeries_4 a U φ k)
variable (e)
def MvPolynomialTopCondition_108 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => matrixInProof_3.OverSubringCondition e.𝒜
def MvPolynomialTopCondition_19 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 7)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), IsRegularIsAdicCompleteCondition p A → (idealValuationSubring p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, mulIdentity a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (idealValuationSubring p A) A → PrImpl e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, mulIdentity a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (idealValuationSubring p A) A → (idealValuationSubring p A).IsPrime →
      PrImpl e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ matrixInProof_3.ValuationPrimesFinrankCondition D.y₀ e.𝔱 T → ∀ z ∈ U.mvPowerSeries_2, ∀ y ∈ D.submoduleSubmodule T D.y₀, ∀ E f, a.subringInProof_3 ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.subringInProof_3 (z'.comp x) (algebraicIndependentEqZero α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, matrixInProof_3.Lift a φ → IsUnit (coeffEqSum e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : supportSup e) (I : subringMvPowerSeries_4 a J φ k), ∃ π, InjectiveRangeCondition_2 I π x
def MvPolynomialTopCondition_55 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 6)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => PrimeMvPolynomialCondition_3 e fun b => (∀ η g β U x, PIntegralAutomorphism D p β → Over a b η g β → mulIdentity a U x →
    EtaleIdealCondition p η ∧ AddSubgroupMatrixWIdentityData a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : supportSup e) x x' y E E', ∀ z ∈ U.mvPowerSeries_2, ∀ z' ∈ V.mvPowerSeries_2, PIntegralAutomorphism D p β → mulIdentity a U x → mulIdentity b V x' →
  a.subringInProof_3 ((e.ι.comp z).comp x) y E → b.subringInProof_3 ((e.ι.comp z').comp x') (algebraicIndependentEqZero β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : supportSup e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.mvPowerSeries_2, Over c a η g 1 ∧ Over c b η' g' β ∧ MvPolynomialIsHomogeneousCondition U T π ∧
      T.TrdegOverCondition ∧ ρ.comp V.j = T.j ∧ EtaleIdealCondition p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ EtaleIdealCondition p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.subringInProof_3 ((e.ι.comp w).comp x₁) y E₁
def MvPolynomialTopCondition_59 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D 𝒞 _ _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ finiteIndexInProof Γ, (HsInProof e N a a' κ e.ι ξ finiteIndexInProof Γ → ∃ α y, ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', DisjointRenamingCondition e.w D α →
    ConstVarSaturationData e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ finiteIndexInProof Γ f = 0) →
      ∃ α y, DisjointRenamingCondition e.w D α ∧ ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, HsInProof e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), matrixInProof_3.OverSpecOpensData a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def MvPolynomialTopCondition_156 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* PadicFrobenius.SubmoduleSystemMatrixCondition e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ → dualNumber a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  ConstVarSaturationData e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0
def MvPolynomialTopCondition_107 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ∃ F, Et e F
def MvPolynomialTopCondition_99 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ F, Et e F → (∀ k, ∀ t ∈ EvalMeasurableSetCondition e, ∃ θ, ∃ t' ∈ EvalMeasurableSetCondition e, PIntegralAutomorphism D p θ ∧ algebraicIndependentEqZero θ D.y₀ = D.y₀ ∧
  padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (t' * F) ∧ affineHeightIdeal p k t' t) ∧ ∃ θ l, SubmoduleSystemMatrixCondition e θ D.y₀ (padicIntDistinct e F) l ∧ ∀ i, e.toRingHomSubtype (l i) = l i
def MvPolynomialTopCondition_110 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ F, Et e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : submoduleSystemCoprime e, ∃ y ∈ D.submoduleSubmodule T D.y₀,
  ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), matrixInProof_3.ValuationPrimesFinrankCondition D.y₀ e.𝔱 T ∧ subalgebraValuationSubring e.H π i ∧ SubmoduleSystemMatrixCondition e θ' y (g * padicIntDistinct e F) l ∧
    (∃ j, subalgebraValuationSubring e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), mvPolynomialInProof_23 e.H π i ν → e.toRingHomSubtype u = u → ∃ θ, ∃ t ∈ EvalMeasurableSetCondition e, PIntegralAutomorphism D p θ ∧
      padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (t * F) ∧ affineHeightIdeal p 1 t (e.H.finrankEqSubmodule ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.submoduleSubmodule T D.y₀, algebraicIndependentEqZero θ x = x) ∧
      ∀ α, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 T α → Commute α θ
def MvPolynomialTopCondition_81 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 6)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => ∀ θ y (E : subringInProof_4 e) l ξ, ∀ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), a.subringInProof_3 ξ y E → SubmoduleSystemMatrixCondition e θ y (g * E) l →
  ∃ x, ∃ ε : submoduleSystemCoprime e, ∃ t ∈ ChevalleyGroups.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ SubalgebraSubringCondition e.H ε ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε ∧ padicIntDistinct e ε = t * g ∧ ∀ G, MatrixLiftCondition e a e.toRingHomSubtype x G →
    ∃ u : submoduleSystemCoprime e, DerivationSubmoduleDiagonalCondition e.H (ChevalleyGroups.evalGt ⊤ e.μ) u ∧ CommuteIsHomogeneousCondition e.toRingHomSubtype G (derivationSubmodule p e.H e.μ e.W * u) ε ∧ diagonal (e.toRingHomSubtype ∘ l) * u = u * diagonal l
def MvPolynomialTopCondition_22 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 7)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ∃ E₀, SubmoduleMatrixCondition e E₀
def MvPolynomialTopCondition_87 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 19)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ k E₀, SubmoduleMatrixCondition e E₀ → (∀ g ∈ HsImpl e k E₀, ∀ g' ∈ HsImpl e k E₀, g * g' ∈ HsImpl e k E₀) ∧
  (∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, affineHeightIdeal p k g 1 ∨ g ∈ ChevalleyGroups.T e.H ⊤ → g ∈ HsImpl e k E₀) ∧ MatrixLiftCondition_4 e k fun {_ a _ _} I => ∀ z ∈ submoduleInProof I E₀, ∀ θ y E (c : submoduleSystemCoprime e),
    ∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, PIntegralAutomorphism D p θ → algebraicIndependentEqZero θ y = y → a.subringInProof_3 ((e.ι.comp z).comp I.x) y E → E * idealEqFinrank θ = padicIntDistinct e c * E →
      affineHeightIdeal p k (g * I.e.map z * c) (I.e.map z) → g ∈ HsImpl e k E₀
def MvPolynomialTopCondition_157 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 20)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ k E₀, 0 < k → SubmoduleMatrixCondition e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ HsImpl e k E₀, ∃ π : submoduleSystemCoprime e,
  subalgebraValuationSubring e.H π i ∧ (∀ ν (u : e.Wˣ), mvPolynomialInProof_23 e.H π i ν → e.toRingHomSubtype u = u → affineHeightIdeal p 1 (h * e.H.finrankEqSubmodule ν u) (e.H.finrankEqSubmodule ν u * h)) ∧ ∃ (x : e.W) (v : MatrixMvPolynomialCondition e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def MvPolynomialTopCondition_65 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 21)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ∀ k E₀, SubmoduleMatrixCondition e E₀ → MatrixLiftCondition_4 e k fun {_ _ U _} I => ∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, U.MvPolynomialIsHomogeneousCondition_2 (submoduleSystemSubring I E₀ g)
def MvPolynomialTopCondition_17 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 9)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, AddSubgroupDiffDifferentiableData a N a' κ U x x' Γ →
  matrixPowerSeries e N a a' κ U.j x x' Γ ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ ∧ subgroupEquiv_3 a a' x x' Γ ∧
  (∀ φ, matrixInProof_3.Lift a' φ → IsUnit (coeffEqSum e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, DisjointRenamingCondition e.w D α ∧ ConstVarSaturationData e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, MvPolynomialIsHomogeneousCondition U V π → AddSubgroupDiffDifferentiableData a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.subMembership 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (matrixInProof_3.isAlgebraicIff γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (idealValuationSubring p A) A → ζ.comp η = z.comp x' → ∃ (V : supportSup e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      MvPolynomialIsHomogeneousCondition U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ AddSubgroupDiffDifferentiableData a N b (matrixInProof_10 p (matrixInProof_3.isAlgebraicIff γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def MvPolynomialTopCondition_95 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 24)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {_ _ U _} I => U.TrdegOverCondition → ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∃ a' κ V π x' g, submoduleInProof_7 N a' κ I n V π x' g ∧ V.TrdegOverCondition
def MvPolynomialTopCondition_85 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ N α y β β' α', TwoFamGenSymData e N α y → PIntegralAutomorphism D p β → PIntegralAutomorphism D p β' → α' * β = β' * α →
  DenEqvCondition D D (p ^ (2 * N)) α' → PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ finiteIndexInProof E E', a.subringInProof_3 ξ (algebraicIndependentEqZero β y) E → a'.subringInProof_3 finiteIndexInProof (algebraicIndependentEqZero α' (algebraicIndependentEqZero β y)) E' →
    ∃ U x x' Γ, AddSubgroupDiffDifferentiableData a N a' (matrixInProof_10 p α') U x x' Γ ∧ ∃ z ∈ U.mvPowerSeries_2, ξ = (e.ι.comp z).comp x ∧ finiteIndexInProof = (e.ι.comp z).comp x' ∧
      ConstVarSaturationData e N a a' (matrixInProof_10 p α') α' (algebraicIndependentEqZero β y) ξ finiteIndexInProof (Γ.map (e.ι.comp z))
def MvPolynomialTopCondition_158 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 11)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ N α, TwoFamGenSymData e N α D.y₀ → DisjointRenamingCondition e.w D α ∧ DenEqvCondition D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ DenEqvCondition D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def MvPolynomialTopCondition_77 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 26)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ N β, PIntegralAutomorphism D p β → (∀ α, SingleLieSubalgebraCases e N α (algebraicIndependentEqZero β D.y₀) → DenEqvCondition D D (p ^ (2 * N)) α → matrixInProof_3.Eqv p 3 α 1 →
    TwoFamGenSymData e N α (algebraicIndependentEqZero β D.y₀)) ∧ ∀ α α', TwoFamGenSymData e N α (algebraicIndependentEqZero β D.y₀) → TwoFamGenSymData e N α' (algebraicIndependentEqZero β D.y₀) → PrimeMvPolynomialCondition_3 e fun b => PrimeMvPolynomialCondition_3 e fun b' => ∀ ξ finiteIndexInProof (E E' : subringInProof_4 e)
      (g : FlipCondition e.s.N e.w.V), b.subringInProof_3 ξ (algebraicIndependentEqZero α (algebraicIndependentEqZero β D.y₀)) E → b'.subringInProof_3 finiteIndexInProof (algebraicIndependentEqZero α' (algebraicIndependentEqZero β D.y₀)) E' → IsUnit g →
      E' * idealEqFinrank α' = g.map e.w.V.subtype * E * idealEqFinrank α → ∃ γ ∈ D.subMembership 3, α' = matrixInProof_3.isAlgebraicIff γ.1 * α
def MvPolynomialTopCondition_111 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 27)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ existsSingle D p 3, ∀ κ₂ ∈ existsSingle D p 3,
  ∀ (U : supportSup e) x x₁ x₂ (Γ g : FlipCondition e.s.N U.S), IsUnit g → AddSubgroupDiffDifferentiableData a N a₁ κ₁ U x x₁ Γ → AddSubgroupDiffDifferentiableData a N a₂ κ₂ U x x₂ (g * Γ) →
    matrixPowerSeries e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def MvPolynomialTopCondition_72 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), IsRegularIsAdicCompleteCondition p A →
  ∀ κ ∈ existsSingle D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', matrixPowerSeries e 0 a b κ j x x' g → matrixInProof_3.OverSpecOpensData a i f → matrixInProof_3.OverSpecOpensData b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, matrixPowerSeries e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ SubfieldCoprimeCondition L κ 1
def MvPolynomialTopCondition_109 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ N k, MatrixLiftCondition_4 e k fun I => ∀ n a' κ V π x' g, submoduleInProof_7 N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), IsRegularIsAdicCompleteCondition p O → Function.Surjective ρ →
    RingHom.ker ρ = idealValuationSubring p O → baseVarInProof ρ (z.comp (π.comp I.x)) → ∃ (V' : supportSup e) (z' : V'.S →+* O), ∃ b π' y g', MvPolynomialIsHomogeneousCondition V V' π' ∧
      submoduleInProof_7 N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ baseVarInProof ρ (z'.comp y)
def MvPolynomialTopCondition_24 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 30)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, submoduleInProof_7 N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def MvPolynomialTopCondition_153 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 31)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ existsSingle D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) → matrixPowerSeries e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃ (V : supportSup e) (w : V.S →+* T), ∃ π y g, PrimeAlgebraicNumbersCondition p φ ψ i ∧
      submoduleInProof_7 N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
end PureShimura.PadicEtaleCharts
