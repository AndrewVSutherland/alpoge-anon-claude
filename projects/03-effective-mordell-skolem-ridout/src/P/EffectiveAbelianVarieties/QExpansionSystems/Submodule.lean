import P.EffectiveAbelianVarieties.QExpansionSystems.System

namespace QExpansionSystems

structure DomainReducedBaseDomainData_2 (σ α β γ S : Type) [Fintype σ] [Fintype α] [Fintype β] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → ℂ
  denominator : σ →₀ ℕ
  differentiableOnIdentity_2 : γ → α
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  hReducedSubsetDomain : reduced ⊆ domain
  lamMemIcc : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  hDomainGtBase : ∀ s a, ∃ B, DegreeMvPowerSeriesCondition domain B fun ξ => base s ξ a
  hDomainGtExp : ∀ s b, ∃ B, DegreeMvPowerSeriesCondition domain B fun ξ => expInProof_13 denominator ξ * fibre s ξ b
  cardGt_4 : ∀ s, ∃ B, DegreeMvPowerSeriesCondition domain B fun ξ => expInProof_13 denominator ξ ^ m * form s ξ
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ finiteIndexInProof ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' finiteIndexInProof ∧
    fibre s ξ = d • fibre s' finiteIndexInProof ∧ form s ξ = c ^ k * d ^ m * form s' finiteIndexInProof
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ finiteIndexInProof ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' finiteIndexInProof ∧
    fibre s ξ = d • fibre s' finiteIndexInProof ∧ form s ξ = c ^ k * d ^ m * form s' finiteIndexInProof
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ‖form s ξ‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ domain ∧
    ∀ s, ∀ ξ ∈ reduced, (∀ c, δ ≤ ‖base s ξ (differentiableOnIdentity_2 c)‖) → ξ ∈ K
  finCasesSubNeZeroNe : ∃ s, ∃ ξ ∈ domain, ∀ c, base s ξ (differentiableOnIdentity_2 c) ≠ 0
  reducedInProof : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

noncomputable def DomainReducedBaseDomainData_2.submoduleInProof_82 {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ}
    (X : DomainReducedBaseDomainData_2 σ α β γ S k m) (K L e : ℕ) (s : S) (ξ : σ → ℂ) (o : Option ((Fin K → α) × (Fin L → β))) : ℂ :=
  expInProof_13 X.denominator ξ ^ L *
    o.elim (X.form s ξ ^ e) fun u => (∏ i, X.base s ξ (u.1 i)) * ∏ i, X.fibre s ξ (u.2 i)

end QExpansionSystems
