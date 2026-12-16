import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

def mvPowerSeries_8 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (α : σ →₀ ℕ) : A :=
  ∏ i, x i ^ α i

def wt {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (ρ i : ℝ≥0∞) ^ α i

def mvPowerSeriesCoeff_2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α

def mvPowerSeries_11 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : Set (MvPowerSeries σ ℂ) :=
  {f | mvPowerSeriesCoeff_2 ρ f < ⊤}

def MvPowerSeriesCondition_5 {σ : Type} (ρ : σ → ℝ≥0) : Prop := ∀ i, 0 < ρ i

def mvPowerSeries_15 (σ : Type) [Fintype σ] : Set (MvPowerSeries σ ℂ) :=
  {f | ∃ ρ : σ → ℝ≥0, MvPowerSeriesCondition_5 ρ ∧ mvPowerSeriesCoeff_2 ρ f < ⊤}

def mvPowerSeriesCoeff {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] (y : σ → A)
    (f : MvPowerSeries σ ℂ) : A :=
  ∑' α : σ →₀ ℕ, MvPowerSeries.coeff α f • mvPowerSeries_8 y α

def ev {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) (x : σ → ℂ) : ℂ := mvPowerSeriesCoeff x f

def finsuppSumFinsuppEquivProdFinsupp {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : Λ ⊕ X →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, β)

def slice {Λ X : Type} (f : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) : MvPowerSeries Λ ℂ :=
  fun γ => MvPowerSeries.coeff (finsuppSumFinsuppEquivProdFinsupp γ β) f

open Classical in
def mvPowerSeries_18 {Λ X : Type} (a : MvPowerSeries Λ ℂ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  fun γ => if (Finsupp.sumFinsuppEquivProdFinsupp γ).2 = 0 then
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp γ).1 a else 0

def mvPowerSeries_16 {Λ X : Type} (β : X →₀ ℕ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  MvPowerSeries.monomial (finsuppSumFinsuppEquivProdFinsupp 0 β) 1

open Classical in
def mvPowerSeries_5 {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => if (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0 then MvPowerSeries.coeff α f else 0

def elimInProof_150 {Y : Type} (s : ℂ) (y : Y → ℂ) : Option Y → ℂ := fun o => Option.elim o s y

def finsuppSumFinsuppEquivProdFinsupp_2 {Y R ArithmeticSubmoduleMatrixCarrier : Type} (γ : Y ⊕ (R ⊕ ArithmeticSubmoduleMatrixCarrier) →₀ ℕ) : ArithmeticSubmoduleMatrixCarrier →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp γ).2).2

def MvPowerSeriesCondition_9 {σ : Type} [Fintype σ] {J : Type} [Fintype J] (a : J → MvPowerSeries σ ℂ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ h : J → MvPowerSeries σ ℂ, (∀ j, h j ∈ mvPowerSeries_15 σ) ∧ f = ∑ j, h j * a j

def arithmeticEqMvPolynomial {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ))
    (x : D → ℂ) : Matrix R D ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))

def idealMvPolynomial_23 {V : Type} (J0Impl : Finset V) (G : V → MvPolynomial V ℂ) :
    Set (Ideal (MvPolynomial V ℂ)) :=
  {𝔭 | 𝔭.IsPrime ∧ (∀ j, j ∉ J0Impl → G j ∈ 𝔭) ∧
    ∀ f ∈ MvPolynomial.supported ℂ (J0Impl : Set V), f ∈ 𝔭 → f = 0}

def MvPowerSeriesCondition_2 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) (c : ℂ),
    mvPowerSeriesCoeff_2 ρ (f + g) ≤ mvPowerSeriesCoeff_2 ρ f + mvPowerSeriesCoeff_2 ρ g ∧
      mvPowerSeriesCoeff_2 ρ (c • f) = (‖c‖₊ : ℝ≥0∞) * mvPowerSeriesCoeff_2 ρ f ∧ mvPowerSeriesCoeff_2 ρ 1 = 1

def MvPowerSeriesCondition_3 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ),
    mvPowerSeriesCoeff_2 ρ (f * g) ≤ mvPowerSeriesCoeff_2 ρ f * mvPowerSeriesCoeff_2 ρ g

def MvPowerSeriesCondition_4 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ ρ' : σ → ℝ≥0), (∀ i, ρ i ≤ ρ' i) →
    ∀ f : MvPowerSeries σ ℂ, mvPowerSeriesCoeff_2 ρ f ≤ mvPowerSeriesCoeff_2 ρ' f

def MvPowerSeriesHasSumCondition : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0), MvPowerSeriesCondition_5 ρ → ∀ F : ℕ → MvPowerSeries σ ℂ,
    ∑' k, mvPowerSeriesCoeff_2 ρ (F k) < ⊤ → ∃ f : MvPowerSeries σ ℂ,
      (∀ α, HasSum (fun k => MvPowerSeries.coeff α (F k)) (MvPowerSeries.coeff α f)) ∧
        mvPowerSeriesCoeff_2 ρ f ≤ ∑' k, mvPowerSeriesCoeff_2 ρ (F k)

def NormedCommRingNormedAlgebraCondition : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ‖(1 : A)‖ ≤ 1 → ∀ (ρ : σ → ℝ≥0) (y : σ → A), (∀ i, ‖y i‖ ≤ (ρ i : ℝ)) →
      ∀ f ∈ mvPowerSeries_11 ρ, ∀ g ∈ mvPowerSeries_11 ρ,
        HasSum (fun α => MvPowerSeries.coeff α f • mvPowerSeries_8 y α) (mvPowerSeriesCoeff y f) ∧
          ‖mvPowerSeriesCoeff y f‖ ≤ (mvPowerSeriesCoeff_2 ρ f).toReal ∧ mvPowerSeriesCoeff y (f + g) = mvPowerSeriesCoeff y f + mvPowerSeriesCoeff y g ∧
          mvPowerSeriesCoeff y (f * g) = mvPowerSeriesCoeff y f * mvPowerSeriesCoeff y g ∧ mvPowerSeriesCoeff y (1 : MvPowerSeries σ ℂ) = 1 ∧
          ∀ c : ℂ, mvPowerSeriesCoeff y (c • f) = c • mvPowerSeriesCoeff y f

def AnalyticAtCondition_6 : Prop :=
  ∀ (σ : Type) [Fintype σ] (Φ : (σ → ℂ) → ℂ),
    AnalyticAt ℂ Φ 0 ↔ ∃ f ∈ mvPowerSeries_15 σ, Φ =ᶠ[𝓝 0] ev f

def MvPowerSeriesCondition_6 : Prop :=
  ∀ f ∈ mvPowerSeries_15 Unit, ∀ g ∈ mvPowerSeries_15 Unit, ev f =ᶠ[𝓝 0] ev g → f = g

def MvPowerSeriesToRealCondition : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (f : MvPowerSeries σ ℂ)
    (x : σ → ℂ), 0 < ρ → r₁ ≤ ρ → r₂ ≤ ρ → mvPowerSeriesCoeff_2 (fun _ => ρ) f < ⊤ →
    (∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ)) → (∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ)) →
    ‖ev (f - mvPowerSeries_5 S n f) x‖ ≤
      (mvPowerSeriesCoeff_2 (fun _ => ρ) f).toReal * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ)

def MvPowerSeriesElimCondition : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (hZeroGe_10 : Λ → ℝ≥0) (hZeroGe_9 : X → ℝ≥0)
    (f : MvPowerSeries (Λ ⊕ X) ℂ),
    mvPowerSeriesCoeff_2 (Sum.elim hZeroGe_10 hZeroGe_9) f = ∑' β : X →₀ ℕ, mvPowerSeriesCoeff_2 hZeroGe_10 (slice f β) * wt hZeroGe_9 β

def InjectiveMvPowerSeriesCondition : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (ρ : σ → ℝ≥0) (ρ' : τ → ℝ≥0)
    (e : (σ →₀ ℕ) → (τ →₀ ℕ)), Function.Injective e → (∀ α, wt ρ' (e α) ≤ wt ρ α) →
    ∀ (f : MvPowerSeries σ ℂ) (g : MvPowerSeries τ ℂ),
      (∀ α, MvPowerSeries.coeff (e α) g = MvPowerSeries.coeff α f) →
      (∀ β, β ∉ Set.range e → MvPowerSeries.coeff β g = 0) → mvPowerSeriesCoeff_2 ρ' g ≤ mvPowerSeriesCoeff_2 ρ f

def mvPowerSeries_23 {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  fun β => MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm β) f

def MvPowerSeriesElimCondition_2 : Prop :=
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (hZeroGe_10 : Λ → ℝ≥0) (hZeroGe_9 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), mvPowerSeriesCoeff_2 (Sum.elim hZeroGe_10 hZeroGe_9) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (hZeroGe_10 i : ℝ)) → (∀ i, ‖x i‖ ≤ (hZeroGe_9 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * mvPowerSeries_8 x β) (ev f (Sum.elim lam x))) ∧
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ) (lam : Λ → ℂ) (x : X → ℂ),
      ev (mvPowerSeries_18 (X := X) a) (Sum.elim lam x) = ev a lam) ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (mvPowerSeries_23 e f) y = ev f (fun i => y (e i)))

def MvPowerSeriesMonomialCondition : Prop :=
  ∀ (σ J : Type) [Fintype σ] [Fintype J] (ρ : σ → ℝ≥0), MvPowerSeriesCondition_5 ρ →
    ∀ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ), (∀ j, mvPowerSeriesCoeff_2 ρ (u j) ≤ wt ρ (α j) / 2) →
    ∀ f ∈ mvPowerSeries_11 ρ, ∃ (h : J → MvPowerSeries σ ℂ) (r : MvPowerSeries σ ℂ),
      f = ∑ j, h j * (MvPowerSeries.monomial (α j) 1 + u j) + r ∧
        ∑ j, mvPowerSeriesCoeff_2 ρ (h j) * wt ρ (α j) ≤ 2 * mvPowerSeriesCoeff_2 ρ f ∧
        ∀ β, MvPowerSeries.coeff β r ≠ 0 → ∀ j, ¬ α j ≤ β

def MvPowerSeriesCoeffCondition_3 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ω : σ → ℕ), (∀ i, 0 < ω i) →
    ∀ (g : MvPowerSeries σ ℂ) (α₀ : σ →₀ ℕ), g ∈ mvPowerSeries_15 σ → MvPowerSeries.coeff α₀ g = 1 →
    (∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 → ∑ i, ω i * α₀ i < ∑ i, ω i * α i) →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0),
      mvPowerSeriesCoeff_2 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1) ≤ wt (fun i => θ ^ ω i) α₀ / 2

def MvPowerSeriesCoeffCondition_2 : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (μ : ℕ), P ∈ mvPowerSeries_15 (Option Y) →
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) P = 0) →
    MvPowerSeries.coeff (Finsupp.single none μ) P ≠ 0 →
    ∀ f ∈ mvPowerSeries_15 (Option Y), ∃ h ∈ mvPowerSeries_15 (Option Y),
      ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α (f - h * P) = 0

def AnalyticAtElimCondition : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : (Option Y → ℂ) → ℂ), AnalyticAt ℂ f 0 → ¬ (f =ᶠ[𝓝 0] 0) →
    ∃ c : Y → ℤ, ¬ ((fun s : ℂ => f (elimInProof_150 s (fun i => s * (c i : ℂ)))) =ᶠ[𝓝 0] 0)

def MvPowerSeriesCondition_8 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (a : ∀ k, J k → MvPowerSeries σ ℂ), (∀ k j, a k j ∈ mvPowerSeries_15 σ) →
    ∀ ε : ℝ≥0, 0 < ε → ∃ ρ : σ → ℝ≥0, MvPowerSeriesCondition_5 ρ ∧ (∀ i, ρ i < ε) ∧ ∃ C : ℝ≥0,
      ∀ k, ∀ f ∈ mvPowerSeries_11 ρ, MvPowerSeriesCondition_9 (a k) f →
        ∃ h : J k → MvPowerSeries σ ℂ, f = ∑ j, h j * a k j ∧
          ∀ j, mvPowerSeriesCoeff_2 ρ (h j) ≤ (C : ℝ≥0∞) * mvPowerSeriesCoeff_2 ρ f

def MvPowerSeriesCondition_7 : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Set (MvPowerSeries σ ℂ)), S ⊆ mvPowerSeries_15 σ →
    ∃ F : Finset (MvPowerSeries σ ℂ), (↑F : Set (MvPowerSeries σ ℂ)) ⊆ S ∧
      ∀ f ∈ S, MvPowerSeriesCondition_9 (fun x : F => (x : MvPowerSeries σ ℂ)) f

def MvPowerSeriesSliceCondition : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (Φ : MvPowerSeries (Λ ⊕ X) ℂ), Φ ∈ mvPowerSeries_15 (Λ ⊕ X) →
    ∃ (A : Finset (X →₀ ℕ)) (U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ),
      (∀ β ∈ A, slice Φ β ≠ 0) ∧ (∀ β ∈ A, U β ∈ mvPowerSeries_15 (Λ ⊕ X) ∧ slice (U β) 0 = 1) ∧
        Φ = ∑ β ∈ A, mvPowerSeries_18 (slice Φ β) * mvPowerSeries_16 β * U β

def IsStrictTotalOrderCondition : Prop :=
  ∀ (Y ArithmeticSubmoduleMatrixCarrier : Type) [Fintype Y] [Fintype ArithmeticSubmoduleMatrixCarrier] (ℓ : ℕ)
    (lt : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Prop), IsStrictTotalOrder (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : ArithmeticSubmoduleMatrixCarrier → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → ArithmeticSubmoduleMatrixCarrier →₀ ℕ),
      (∀ i, lt (β' i) (β i) ∧ UnlikelyIntersections.F.zilberPinkHeightsIdentity κ (β i) = UnlikelyIntersections.F.zilberPinkHeightsIdentity κ (β' i)) ∧
      ∀ Φ ∈ mvPowerSeries_15 (Y ⊕ ArithmeticSubmoduleMatrixCarrier), ∃ mvPowerSeries_55 ∈ mvPowerSeries_15 (Y ⊕ (Fin r ⊕ ArithmeticSubmoduleMatrixCarrier)),
        (∀ γ γ' : Y ⊕ (Fin r ⊕ ArithmeticSubmoduleMatrixCarrier) →₀ ℕ, MvPowerSeries.coeff γ mvPowerSeries_55 ≠ 0 →
          MvPowerSeries.coeff γ' mvPowerSeries_55 ≠ 0 → UnlikelyIntersections.F.zilberPinkHeightsIdentity κ (finsuppSumFinsuppEquivProdFinsupp_2 γ) = UnlikelyIntersections.F.zilberPinkHeightsIdentity κ (finsuppSumFinsuppEquivProdFinsupp_2 γ') →
          finsuppSumFinsuppEquivProdFinsupp_2 γ = finsuppSumFinsuppEquivProdFinsupp_2 γ') ∧
        ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ C : ℕ, ∀ (y : Y → ℂ) (lam : Fin r → ℂ) (ν : ArithmeticSubmoduleMatrixCarrier → ℂ),
          (∀ i, ‖y i‖ < (ρ : ℝ)) → (∀ j, ‖ν j‖ < (ρ : ℝ)) → (∀ i, ‖lam i‖ ≤ (ρ : ℝ) ^ C) →
          (∀ i, mvPowerSeries_8 ν (β i) = lam i * mvPowerSeries_8 ν (β' i)) →
          ev mvPowerSeries_55 (Sum.elim y (Sum.elim lam ν)) = ev Φ (Sum.elim y ν)

def ContDiffAtSubmatrixCondition : Prop :=
  ∀ (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ)),
    ContDiffAt ℂ 1 h 0 →
    (∀ (k : ℕ) (e₁ : Fin k → R) (e₂ : Fin k → D), ((arithmeticEqMvPolynomial h 0).submatrix e₁ e₂).det = 0 →
      ∀ᶠ x in 𝓝 0, ((arithmeticEqMvPolynomial h x).submatrix e₁ e₂).det = 0) →
    (arithmeticEqMvPolynomial h 0).rank < Fintype.card D →
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0

def MvPolynomialSupportedCondition_2 : Prop :=
  ∀ (V : Type) [Fintype V] (J0Impl : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ),
    (∀ j, j ∉ J0Impl → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑J0Impl : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ) →
    (idealMvPolynomial_23 J0Impl G).Finite ∧ (idealMvPolynomial_23 J0Impl G).ncard ≤ δ ^ (Fintype.card V - J0Impl.card)

def MvPowerSeriesCondition : Prop :=
  MvPowerSeriesCondition_2 → MvPowerSeriesCondition_3 → MvPowerSeriesCondition_4 → MvPowerSeriesHasSumCondition → NormedCommRingNormedAlgebraCondition → AnalyticAtCondition_6 → MvPowerSeriesCondition_6 → MvPowerSeriesToRealCondition → MvPowerSeriesElimCondition → InjectiveMvPowerSeriesCondition → MvPowerSeriesElimCondition_2 → MvPowerSeriesMonomialCondition → MvPowerSeriesCoeffCondition_3 → MvPowerSeriesCoeffCondition_2 → MvPowerSeriesCondition_8 → MvPowerSeriesCondition_7 →
    MvPowerSeriesSliceCondition → IsStrictTotalOrderCondition → ContDiffAtSubmatrixCondition → MvPolynomialSupportedCondition_2 →
      UnlikelyIntersections.F.AnalyticAtAnalyticOrderAtCondition ∧ UnlikelyIntersections.F.IsStrictTotalOrderCondition_2 ∧ UnlikelyIntersections.F.AnalyticAtCondition_9 ∧ UnlikelyIntersections.F.AnalyticAtMatrixCondition ∧ MvPolynomialSupportedCondition_2

theorem valueEqZero_229 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : mvPowerSeriesCoeff_2 ρ 0 = 0 := by
  simp [mvPowerSeriesCoeff_2]

theorem mvPolynomialDistinct_37 (V : Type) [Fintype V] (δ : ℕ) (G : V → MvPolynomial V ℂ) :
    ∀ j, j ∉ (Finset.univ : Finset V) → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑(Finset.univ : Finset V) : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ :=
  fun j hj => absurd (Finset.mem_univ j) hj

theorem isStrictTotalOrderEmpty :
    IsStrictTotalOrder (Empty →₀ ℕ) (fun _ _ => False) ∧
      (∀ a b c : Empty →₀ ℕ, False → (fun _ _ => False) (a + c) (b + c)) ∧
      ∀ b : Empty →₀ ℕ, b ≠ 0 → False :=
  ⟨{ trichotomous := fun a b _ _ => Subsingleton.elim a b,
     irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
   fun _ _ _ h => h, fun _ hb => hb (Subsingleton.elim _ _)⟩

end

end UnlikelyIntersections.B
