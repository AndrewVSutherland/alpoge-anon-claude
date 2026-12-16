module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.ExistsPrimeCharP
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

theorem hNeIsHomogeneous : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ submoduleInProof_123 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s, hs⟩ := existsPrimeCharP
  refine ⟨s + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  have hDepPos_3 : ∀ i : Fin 2, 1 ≤ depInProof 2 (m + 1) i := fun _ => Nat.succ_pos m
  obtain ⟨κ, hκ⟩ := mvPolynomialNeIsHomogeneous_2 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hMem_37 => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨Q, γ, hAevalGtElim, hQ, wittVector_131⟩ := submoduleDistinct hP hP0
  have hγ : γ ≤ ((2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 hAevalGtElim
    have hle := depIffSupport.1 (submoduleLeAdd hQ) a ha
    have heq := depIffSupport_2.1 wittVector_131 a ha
    push_cast at hle ⊢
    linarith
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ :=
    hκ p hMem_37 K (Fin 2) (depInProof 2 (m + 1)) Q γ hDepPos_3 (by simp) hAevalGtElim wittVector_131 hγ
  refine ⟨h, δ, listHeightLog, hh, hδ, Submodule.span_mono ?_ (rMemSubmodule wittVector_131 (grpOverMemSubmoduleDep hDepPos_3 hh) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  have hI' : 2 * (m + 1) * asIdealEqP p 1 I ≤ ((8 * (m + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast at hIc ⊢
    have hm0 : (0 : ℝ) ≤ 2 * (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hIc hm0]
  have hD := submoduleMembership_23 hQ hI'
  exact ⟨_, by exact_mod_cast hD, A, hA, rfl⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
