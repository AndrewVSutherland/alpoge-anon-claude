import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.Reduce

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory

open MvPowerSeries IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

noncomputable section

theorem finsuppLeCard {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (J : Finset (Fin 4)) (N w : ℕ) {m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (Φ : ι → addSubmonoidInProof →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ x (c : ℂ) q, Φ x (c • q) = c • Φ x q)
    (hPolynomialMembership : ∀ x, ∀ i ∈ J, Φ x (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0)
    (μ : κ → Fin m →₀ ℕ) (hμ : Function.Injective μ) (maxAbsoluteValue : Fin m → ℕ)
    (finsuppWeight_36 : ∀ ν, Finsupp.weight maxAbsoluteValue (μ ν) < w)
    (hgood : ∀ t : ι → MvPowerSeries (Fin m) ℂ, ∃ q ∈ submoduleInProof J N, ∀ x, t x - Φ x q ∈ idealMvPowerSeries_6 maxAbsoluteValue w) :
    Fintype.card ι * Fintype.card κ ≤ (N + 1) ^ J.card := by
  classical
  let Ψ : addSubmonoidInProof →ₗ[ℂ] (ι × κ → ℂ) :=
    { toFun := fun q p => coeff (μ p.2) (Φ p.1 q)
      map_add' := fun a b => by
        funext p
        simp [map_add]
      map_smul' := fun c q => by
        funext p
        simp [hΦ] }
  have hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i))) = 0 := by
    intro q i hi
    funext p
    show coeff (μ p.2) (Φ p.1 _) = 0
    rw [map_mul, hPolynomialMembership p.1 i hi, mul_zero, map_zero]
  have submoduleInProof_682 : ∀ q ∈ submoduleInProof J N, Ψ q ∈ Submodule.span ℂ (Set.range fun n => Ψ (polynomialIdentity J N n)) := by
    intro q hq
    have hle : Submodule.map Ψ (submoduleInProof J N) ≤ Submodule.span ℂ (Set.range fun n => Ψ (polynomialIdentity J N n)) := by
      rw [submoduleInProof, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact reduce Λ J N Ψ hΨ a b h
    exact hle (Submodule.mem_map_of_mem hq)
  have htop : Submodule.span ℂ (Set.range fun n => Ψ (polynomialIdentity J N n)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨q, hq, hqt⟩ := hgood fun x => ∑ ν, v (x, ν) • monomial (μ ν) (1 : ℂ)
    have hvImpl : Ψ q = v := by
      funext p
      obtain ⟨x, hValuePos_28⟩ := p
      have h1 := hqt x (μ hValuePos_28) (finsuppWeight_36 hValuePos_28)
      rw [map_sub, sub_eq_zero] at h1
      show coeff (μ hValuePos_28) (Φ x q) = v (x, hValuePos_28)
      rw [← h1, map_sum, Finset.sum_eq_single hValuePos_28]
      · rw [coeff_smul, coeff_monomial_same, mul_one]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomial, if_neg (fun h => hν (hμ h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← hvImpl]
    exact submoduleInProof_682 q hq
  have := finrankLeCard_9 J N Ψ
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at this
  exact this

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {m : ℕ}

def algebIdentity (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (maxAbsoluteValue : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ submoduleInProof J N, ∀ γ ∈ Γ, t γ - polynomialInProof_2 Λ u (p1 + γ) q ∈ idealMvPowerSeries_6 maxAbsoluteValue W

section IsGoodRule

variable (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
  (N : ℕ) (maxAbsoluteValue : Fin m → ℕ) (W : ℕ)

theorem algebIdentity_4 (t1 t2 : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h1 : algebIdentity Λ u p1 Γ J N maxAbsoluteValue W t1) (h2 : algebIdentity Λ u p1 Γ J N maxAbsoluteValue W t2) :
    algebIdentity Λ u p1 Γ J N maxAbsoluteValue W (t1 + t2) := by
  obtain ⟨q1Impl, hq1Impl, e1⟩ := h1
  obtain ⟨q2Impl, hq2Impl, e2⟩ := h2
  refine ⟨q1Impl + q2Impl, Submodule.add_mem _ hq1Impl hq2Impl, fun γ hγ => ?_⟩
  rw [Pi.add_apply, map_add, show ∀ a b c d : MvPowerSeries (Fin m) ℂ,
    a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by ring]
  exact Ideal.add_mem _ (e1 γ hγ) (e2 γ hγ)

theorem algebIdentity_2 : algebIdentity Λ u p1 Γ J N maxAbsoluteValue W 0 :=
  ⟨0, Submodule.zero_mem _, fun γ _ => by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩

theorem algebIdentityMembership {α : Type} (s : Finset α) (t : α → (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : ∀ a ∈ s, algebIdentity Λ u p1 Γ J N maxAbsoluteValue W (t a)) : algebIdentity Λ u p1 Γ J N maxAbsoluteValue W (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algebIdentity_2 Λ u p1 Γ J N maxAbsoluteValue W
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact algebIdentity_4 Λ u p1 Γ J N maxAbsoluteValue W _ _ (h x (Finset.mem_insert_self x s))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem algebIdentity_3 (t t' : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : algebIdentity Λ u p1 Γ J N maxAbsoluteValue W t') (he : ∀ γ ∈ Γ, t γ = t' γ) : algebIdentity Λ u p1 Γ J N maxAbsoluteValue W t := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, fun γ hγ => by rw [he γ hγ]; exact e γ hγ⟩

end IsGoodRule

end

end IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory

