import P.EffectiveAbelianVarieties.QExpansionSystems.System

namespace QExpansionSystems

structure DomainReducedBaseDomainData (σ α β δ S : Type) [Fintype σ] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → δ → ℂ
  denominator : σ →₀ ℕ
  size : (σ → ℂ) → ℝ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  hReducedSubsetDomain : reduced ⊆ domain
  lamMemIcc : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  hDomainGtBase : ∀ s a, ∃ B, DegreeMvPowerSeriesCondition domain B fun ξ => base s ξ a
  hDomainGtExp : ∀ s b, ∃ B, DegreeMvPowerSeriesCondition domain B fun ξ => expInProof_13 denominator ξ * fibre s ξ b
  cardGt_4 : ∀ s j, ∃ B, DegreeMvPowerSeriesCondition domain B fun ξ => expInProof_13 denominator ξ ^ m * form s ξ j
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ finiteIndexInProof ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' finiteIndexInProof ∧
    fibre s ξ = d • fibre s' finiteIndexInProof ∧ form s ξ = (c ^ k * d ^ m) • form s' finiteIndexInProof
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ finiteIndexInProof ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' finiteIndexInProof ∧
    fibre s ξ = d • fibre s' finiteIndexInProof ∧ form s ξ = (c ^ k * d ^ m) • form s' finiteIndexInProof
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ∀ j, ‖form s ξ j‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ K ⊆ domain ∧ ∀ ξ ∈ reduced, size ξ ≤ r → ξ ∈ K
  reducedInProof : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

namespace DomainReducedBaseDomainData

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype γ] {k m : ℕ} (X : DomainReducedBaseDomainData σ α β δ S k m)

def ReducedBaseCondition (χ : γ → α) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s, ∀ ξ ∈ X.reduced, ∃ c, ‖X.base s ξ (χ c)‖ ≤ C * Real.exp (-(t * X.size ξ))

def toAffinePoint_2 (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced, ∃ j, c * Real.exp (-(r * X.size ξ)) ≤ ‖X.form s ξ j‖

noncomputable def submoduleInProof_82 (χ : γ → α) (e n : ℕ) (s : S) (ξ : σ → ℂ) (o : (Bool ⊕ δ) × α × β) : ℂ :=
  expInProof_13 X.denominator ξ ^ (m * e + 1) * (X.base s ξ o.2.1 * X.fibre s ξ o.2.2 *
    o.1.elim (fun b => (bif b then (∏ c, X.base s ξ (χ c)) * X.base s ξ o.2.1 ^ n else X.base s ξ o.2.1 ^ (k * e)) *
      X.fibre s ξ o.2.2 ^ (m * e)) fun j => X.form s ξ j ^ e)

structure SizedImpl [Fintype α] [Fintype β] [Fintype δ] [Fintype S] (A : ℕ) : Prop where
  card : Fintype.card σ ≤ A ∧ Fintype.card α ≤ A ∧ Fintype.card β ≤ A ∧ Fintype.card δ ≤ A ∧ Fintype.card S ≤ A
  degree : X.denominator.degree ≤ A
  base : ∀ s a, DegreeMvPowerSeriesCondition X.domain A fun ξ => X.base s ξ a
  fibre : ∀ s b, DegreeMvPowerSeriesCondition X.domain A fun ξ => expInProof_13 X.denominator ξ * X.fibre s ξ b
  form : ∀ s j, DegreeMvPowerSeriesCondition X.domain A fun ξ => expInProof_13 X.denominator ξ ^ m * X.form s ξ j
  upper : ∀ ξ ∈ X.reduced, ∀ B : ℕ, A ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ X.domain ∧ ∀ s,
    (∀ a, ‖X.base s (fun j => ξ j + t) a‖ ≤ A) ∧ (∀ b, ‖X.fibre s (fun j => ξ j + t) b‖ ≤ A) ∧
      ∀ l, ‖X.form s (fun j => ξ j + t) l‖ ≤ A

end DomainReducedBaseDomainData

def domainInProof (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end QExpansionSystems
