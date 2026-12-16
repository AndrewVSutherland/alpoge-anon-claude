import P.EffectiveAbelianVarieties.QExpansionSystems.CardElim
import P.EffectiveAbelianVarieties.QExpansionSystems.Transfer

namespace QExpansionSystems

open ExplicitAbelianVarieties

private theorem MultisetCardCondition.isAlgebraicAdjoin_4 {n : ℕ} {z : ℂ} (h : MultisetCardCondition n z) : IsAlgebraic ℚ z := by
  obtain ⟨l, -, hl, rfl⟩ := h
  refine (IsIntegral.multiset_sum fun ζ hζ => ?_).isAlgebraic
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hl ζ hζ)
  exact IsIntegral.of_pow hk (e ▸ isIntegral_one)

theorem System.domainGtForm_2 {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    (X : System σ ι S B) {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.ReducedHasDerivAtCondition y)
    (hl : X.DominatesImpl y (y l)) (hNeInProof : ∃ p ∈ X.coneImpl, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    PolynomialMvPolynomialCondition_11 X.coneImpl (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := hNeInProof
  obtain ⟨G, h₁, h₂, h₃⟩ := isHomogeneousNeEval_2 (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.elimCone y f) (by simp [add_comm]) (r := systemInProof B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.vEqZero_9 X.analyticOnNhdValue hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.pMemElimCone_2 X.analyticOnNhdValue (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', finiteIndexInProof, hAevalIffEval, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' finiteIndexInProof f‖ ≤ C * ‖(c * d) • (X.value s' finiteIndexInProof ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' finiteIndexInProof hAevalIffEval) (norm_nonneg _))
    (System.evalEqZero_32 X.analyticOnNhdValue) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := mvPolynomialSingle σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄⟩ := X.isHomogeneousNeCoeff ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (systemInProof B)) h₂
  refine PolynomialMvPolynomialCondition_11.mvPolynomialToRingHom_2 k₁ k₂ (fun d => (k₃ d).isAlgebraicAdjoin_4) fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (k₄ p hp)
  cases o <;> rfl

end QExpansionSystems
