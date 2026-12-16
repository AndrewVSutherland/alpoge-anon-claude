import Mathlib

namespace QExpansionSystems

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def expInProof_13 (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def SummableExpCondition (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * expInProof_13 d ξ) (F ξ)

def MultisetCardCondition {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def DegreeMvPowerSeriesCondition (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, SummableExpCondition H a F ∧ ∀ d, MultisetCardCondition ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  cardLePow_3 : Fintype.card σ ≤ B
  cardBound_10 : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  hReducedSubsetDomain : reduced ⊆ domain
  lamMemIcc : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  domainGtNull : ∀ s i, DegreeMvPowerSeriesCondition domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ finiteIndexInProof ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' finiteIndexInProof
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ finiteIndexInProof ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' finiteIndexInProof
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def coneImpl : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def DominatesImpl (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def ReducedHasDerivAtCondition (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def systemInProof (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def systemInProof_5 (B : ℕ) : ℕ := (systemInProof B + 1) ^ (B + 1)

def systemInProof_3 (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * systemInProof B + 2) ^ (2 * B * systemInProof B) * (systemInProof_5 B + 1)) ^ 3 ^ systemInProof_5 B

def systemInProof_2 (B : ℕ) : ℕ := systemInProof_5 B + systemInProof_3 B * B

def SystemMvPolynomialCondition : Prop := ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (systemInProof B) ∧ ∀ p ∈ X.coneImpl, eval (L p) P = 0

def SystemDominatesCondition : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.ReducedHasDerivAtCondition y → X.DominatesImpl y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (systemInProof B) ∧
      G.coeff (Finsupp.single none (systemInProof B)) ≠ 0 ∧ ∀ p ∈ X.coneImpl, eval (fun o => p (o.elim f y)) G = 0

def SystemCardCondition : Prop := ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B → X.ReducedHasDerivAtCondition y →
  (∀ j, X.DominatesImpl y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J → L) (w : κ → L),
    ∀ p ∈ X.coneImpl, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + systemInProof_2 B * finrank ℚ L

end QExpansionSystems
