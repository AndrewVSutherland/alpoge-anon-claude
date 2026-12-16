import P.TranscendenceValuations.TranscendenceBasisExistence.GeneralPositionUniformBounds
import P.TranscendenceValuations.CurvePlaces.EncardIsTranscendenceBasis
import P.TranscendenceValuations.ResidueMaps.TransitionMap

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Filter Module MvPowerSeries
section uniformMordellCountSharpEqRoot
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure SubringDerivationMvPowerSeriesData (t : σ → F) (D : σ → Derivation k F F) (τ : F →ₐ[k] MvPowerSeries σ F) : Prop extends subringInProof_4 t D where
  const : ∀ f, constantCoeff (τ f) = f
  aevalEqPolynomial : ∀ f i α, coeff α (τ (D i f)) = (α i + 1) * coeff (α + Finsupp.single i 1) (τ f)
variable (τ : F →ₐ[k] MvPowerSeries σ F)
def freeAlgebraLePow {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) : MvPowerSeries σ K := ∑ i, C (u i) * map (algebraMap F K) (τ (c i))
def mvPowerSeries_2 (U : Set K) : Set (MvPowerSeries σ K) := {s | ∃ (n : ℕ) (u : Fin n → K) (c : Fin n → F), range u ⊆ U ∧ s = freeAlgebraLePow τ u c}
variable (k F) in
def Box (U : Set K) (N : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (t : σ → F) (D : _) (τ : _) (ω : σ → ℕ) (γ : σ →₀ ℕ), SubringDerivationMvPowerSeriesData (k := k) t D τ ∧ (∀ i, 0 < ω i ∧ γ i = N) ∧
  ∃ s ∈ mvPowerSeries_2 τ U, coeff γ s ≠ 0 ∧ ∀ γ' ≠ γ, coeff γ' s ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ'
def RangeOrderCondition (U : Submodule k K) (a : ℕ) : Prop := ∀ (L : Type) [Field L] [Algebra k L] (x : K →ₐ[k] L) (f : F →ₐ[k] L), (∀ j > 0, ∀ n (u : Fin n → K) c, range u ⊆ (U ^ j :) →
  (a * j : ℕ) ≤ (freeAlgebraLePow τ u c).order → ∑ i, x (u i) * f (c i) = 0) → ∀ c, IsAlgebraic x.fieldRange (f c)
def OrderLinearOrderCondition (U : Submodule k K) (T : ℕ) : Prop := ∀ j > 0, ∀ s ∈ mvPowerSeries_2 τ ((U ^ j :) : Set K), s ≠ 0 → s.order ≤ (T * j : ℕ)
def coeffToDegLex [LinearOrder σ] (U : Set K) : Set (σ →₀ ℕ) := {γ | ∃ s ∈ mvPowerSeries_2 τ U, coeff γ s ≠ 0 ∧ ∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ'}
variable (F) in
def finrankLeMinpoly (U : Set K) : ℕ := finrank F (span F U)
variable (k) in
def AdjoinDerivationCondition (U : Set K) : Prop := adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤
def ratFuncSubmodule (D : σ → Derivation k K K) (m : ℕ) : Submodule k K := submoduleInProof_153 D m fun _ => 1
variable (k K) in
def subringInProof (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), subringInProof_4 (k := k) z D ∧ ∃ g ≠ 0, TwoFamGenSymData D m (fun O => (ht z O)⁻¹) g
end uniformMordellCountSharpEqRoot
def SubalgebraEndCondition (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (q : ℕ), (F →ₐ[k] MvPowerSeries (Fin q) F) → Submodule k K → Prop) : Prop :=
  BGtPrimePrimeSetoidData fun k F K _ _ _ _ _ _ => IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → ∀ q t D τ U, SubringDerivationMvPowerSeriesData t D τ → U.FG → p k F K q τ U
def AlgebrConditionCondition_2 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ), (K →ₐ[k] MvPowerSeries (Fin n) K) → Submodule k K → Prop) : Prop :=
  CharZeroCondition_5 fun k K _ _ _ => NumberFieldHeightOneSpectrum k K → ∀ n t D τ U, SubringDerivationMvPowerSeriesData t D τ → U.FG → p k K n τ U
def AlgebrCondition : Prop := (FrameElimCondition_2 fun _ _ _ _ _ _ _ _ t D => (∃ τ, SubringDerivationMvPowerSeriesData t D τ) ∧ ∀ τ, SubringDerivationMvPowerSeriesData t D τ → ∀ i, τ (t i) = C (t i) + X i) ∧
  SubalgebraEndCondition fun k F K _ _ _ _ _ _ _ τ _ => ∀ n (u : Fin n → K) (c : Fin n → F), freeAlgebraLePow τ u c = 0 ↔ ∑ i, u i ⊗ₜ[k] c i = 0
def UniformBoundsCondition_4 : Prop := CharZeroCondition_5 fun k L _ _ _ => ∀ (A B σ σ' ι : Type) [Field A] [Field B] [Algebra k A] [Algebra k B] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  (t : σ → A) D τ (t' : σ' → B) D' τ' (a : A →ₐ[k] L) (b : B →ₐ[k] L) (u : ι → A) (c : ι → B) (n : ℕ), SubringDerivationMvPowerSeriesData (k := k) t D τ → SubringDerivationMvPowerSeriesData (k := k) t' D' τ' →
    (∀ α, α.degree < n → ∑ i, a (u i) * b (coeff α (τ' (c i))) = 0) → ∀ α, α.degree < n → ∑ i, a (coeff α (τ (u i))) * b (c i) = 0
def SubmoduleTrdegCondition : Prop := CharZeroCondition_5 fun F K _ _ _ => ∀ (U : Submodule F K) (d : ℕ), U.FG → Algebra.trdeg F K ≤ d → (∃ C, ∀ j, finrank F (U ^ j :) ≤ C * (j + 1) ^ d) ∧
  (U ≠ ⊥ → ∃ᶠ j in atTop, finrank F (U ^ (3 * j) :) ≤ 2 * 3 ^ d * finrank F (U ^ j :))
def ArtinLSeriesImpl : Prop := SubalgebraEndCondition fun k F K _ _ _ _ _ _ q τ U => IsLowerSet (coeffToDegLex τ (U : Set K)) ∧ (∀ s ∈ mvPowerSeries_2 τ (U : Set K), s ≠ 0 → ∃ γ ∈ coeffToDegLex τ (U : Set K), s.order = γ.degree) ∧
  ∀ B N, (∀ γ ∈ coeffToDegLex τ (U : Set K), γ.degree ≤ B) → N * (B + 1) ^ (q - 1) < (coeffToDegLex τ (U : Set K)).ncard → Box k F ((U ^ q :) : Set K) N
def BasisIntermediateFieldCondition : Prop := AlgebrConditionCondition_2 fun k K _ _ _ n τ U => (∀ b, b ^ n < finrank k U → ∃ s ∈ mvPowerSeries_2 τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) ∧ (∃ T, OrderLinearOrderCondition τ U T) ∧
  ∀ b > 0, ∀ c > 0, (∃ s ∈ mvPowerSeries_2 τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) → ∃ j > 0, ∃ a, b * j ≤ c * a ∧ OrderLinearOrderCondition τ (U ^ j) (2 * c * a) ∧
    ∃ s ∈ mvPowerSeries_2 τ ((U ^ j :) : Set K), s ≠ 0 ∧ (c * a : ℕ) ≤ s.order
def IdealMvPolynomialCondition_3 : Prop := CharZeroCondition_5 fun k K _ _ _ => IntermediateFieldCharZeroCondition k K → ∀ (ρ ρ' : ∀ (L : Type) [Field L] [Algebra k L], (K →ₐ[k] L) → (K →ₐ[k] L) → Prop) (d : ℕ),
  (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (α : L →ₐ[k] L') x x', ρ L' (α.comp x) (α.comp x') ↔ ρ L x x') →
  (∀ (L : Type) [Field L] [Algebra k L] x x', (∀ x'', ρ L x x' → ρ L x' x'' → ρ' L x x'') ∧ (ρ' L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) ≤ d)) →
  ∀ (L : Type) [Field L] [Algebra k L] x x', ρ L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) = d →
    ∃ F : IntermediateField k K, NumberFieldHeightOneSpectrum F K ∧ Algebra.trdeg F K = d ∧ ∀ a ∈ F, IsAlgebraic x.fieldRange (x' a)
def OrderIntermediateFieldCondition : Prop := AlgebrConditionCondition_2 fun k K _ _ _ n τ U => ∀ a > 0, (∃ s ∈ mvPowerSeries_2 τ (U : Set K), s ≠ 0 ∧ (2 ^ n * a : ℕ) ≤ s.order) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ NumberFieldHeightOneSpectrum F K ∧
  ∀ q (t : Fin q → F) D τ', SubringDerivationMvPowerSeriesData (k := k) t D τ' → RangeOrderCondition τ' U a ∧ ∀ T, OrderLinearOrderCondition τ U T → OrderLinearOrderCondition τ' U T
def MatrixZModCondition_3 : Prop := SubalgebraEndCondition fun _ _ K _ _ _ _ _ _ q τ U => ∀ a, RangeOrderCondition τ U a → ∃ j > 0, ∃ (S : Finset (MvPowerSeries (Fin q) K)) (N : ℕ),
  (∀ s ∈ S, s ∈ mvPowerSeries_2 τ ((U ^ j :) : Set K) ∧ (a * j : ℕ) ≤ s.order) ∧ ∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))
def MvPowerSeriesOrderCondition : Prop := SubalgebraEndCondition fun k F K _ _ _ _ _ _ q τ U => U ≠ ⊥ → AdjoinDerivationCondition k (U : Set K) → 0 < q → ∀ (a N : ℕ) (S : Finset (MvPowerSeries (Fin q) K)), (∀ s ∈ S, s ∈ mvPowerSeries_2 τ (U : Set K) ∧ a ≤ s.order) →
  (∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))) → ∀ᶠ j in atTop, (coeffToDegLex τ ((U ^ (3 * j) :) : Set K)).Finite →
    finrankLeMinpoly F ((U ^ j :) : Set K) * (a * j + q - 1).choose q ≤ (coeffToDegLex τ ((U ^ (3 * j) :) : Set K)).ncard * finrankLeMinpoly F ((U ^ (3 * j) :) : Set K)
def TrdegSubmoduleCondition_4 : Prop := ∀ n₀, ∃ c, CharZeroCondition_5 fun k K _ _ _ => IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → AdjoinDerivationCondition k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ NumberFieldHeightOneSpectrum F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
def AlgebrConditionArtinLSeriesCondition : Prop := MatrixIsHomogeneousCondition → AlgebrCondition → SubmoduleTrdegCondition → ArtinLSeriesImpl → BasisIntermediateFieldCondition → OrderIntermediateFieldCondition → MatrixZModCondition_3 → MvPowerSeriesOrderCondition → TrdegSubmoduleCondition_4
def IntermediateFieldInrInlCondition : Prop := BGtPrimePrimeSetoidData fun k F K _ _ _ _ _ _ => ∀ (U : Submodule k K) N, (U ≠ ⊥ → Box k k (U : Set K) N) ∧ (Box k F (U : Set K) N →
  (∀ j, ∀ N' ≤ j * N, Box k F ((U ^ j :) : Set K) N') ∧ (∀ c ≠ 0, ∀ U' : Set K, (∀ u ∈ U, c * u ∈ U') → Box k F U' N) ∧
  ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra F F'] [Algebra F' K] [IsScalarTower k F F'] [IsScalarTower F F' K] (U' : Submodule k K),
    Box F F' (span F (U' : Set K) : Set K) N → Box k F' ((U * U' :) : Set K) N)
def SubringSpanCondition : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => NumberFieldHeightOneSpectrum k K → LeadInlCarrier F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D' m,
  subringInProof_4 (k := k) z D → subringInProof_4 (k := F) (j ∘ z) D' → ratFuncSubmodule D' m = span F (j '' ratFuncSubmodule D m)
def SubringIsAlgebraicCondition : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ m, (ratFuncSubmodule D m).FG ∧ (∀ m', ratFuncSubmodule D m * ratFuncSubmodule D m' ≤ ratFuncSubmodule D (m + m')) ∧ (∀ σ' [Fintype σ'] [DecidableEq σ'] (z' : σ' → K) D', subringInProof_4 (k := k) z' D' →
    ∃ c ≠ 0, ∀ m g, g ∈ ratFuncSubmodule D m ↔ c ^ m * g ∈ ratFuncSubmodule D' m) ∧ (subringInProof k K m ↔ ratFuncSubmodule D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ ratFuncSubmodule D m, ∃ g' ∈ ratFuncSubmodule D m, a = g / g'}) K) ∧
  (subringInProof k K m → (∀ j > 0, subringInProof k K (j * m)) ∧ Box k K (ratFuncSubmodule D (Fintype.card σ * m) : Set K) 1) ∧ (GeneralType k K → ∃ m > 0, ratFuncSubmodule D m ≠ ⊥ ∧ AdjoinDerivationCondition k (ratFuncSubmodule D m : Set K))
end UniformBounds
