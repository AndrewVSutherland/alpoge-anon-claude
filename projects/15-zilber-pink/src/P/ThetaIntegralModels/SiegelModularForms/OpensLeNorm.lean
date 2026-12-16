module
public import P.ThetaIntegralModels.SiegelModularForms.SubalgebraSubalgebraOpens
public import P.ThetaIntegralModels.ThetaConstants.NormGtExp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem normBoundInProof_252 {c C C' : ℝ} {D D' : ℕ} {F : subalgebraOpens g}
    (h : ∀ x : opensInProof g, SiegelCondition c (matrixInProof_68 x.1) → ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D)
    (hC : C ≤ C') (hC' : 0 ≤ C') (hD : D ≤ D') :
    ∀ x : opensInProof g, SiegelCondition c (matrixInProof_68 x.1) → ‖F.1 x‖ ≤ C' * (1 + ‖x.1 none‖) ^ D' := by
  intro x hx
  have h1 : (1 : ℝ) ≤ 1 + ‖x.1 none‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (0 : ℝ) ≤ (1 + ‖x.1 none‖) ^ D := by positivity
  calc ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := h x hx
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D := mul_le_mul_of_nonneg_right hC hp
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hD) hC'

private theorem algebraMapIdentity_615 (r : ℚ) (x : opensInProof g) :
    (algebraMap ℚ (subalgebraOpens g) r).1 x = (r : ℂ) := by
  have h : algebraMap ℚ (subalgebraOpens g) = (algebraMap ℂ (subalgebraOpens g)).comp (algebraMap ℚ ℂ) :=
    RingHom.ext_rat _ _
  rw [h]
  rfl

private theorem subalgebraOpensEqProdCexp (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) (x : opensInProof g) :
    (subalgebraOpens_9 s M c).1 x = prodCexp_2 s (matrixInProof_68 x.1) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  show prodCexp s M (matrixInProof_68 x.1) 0 c = _
  unfold prodCexp
  congr 1
  funext j
  push_cast
  simp

theorem opensLeNorm {M : ℕ} {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens_2 g M) {c : ℝ}
    (hc : 0 < c) : ∃ (C : ℝ) (D : ℕ), ∀ x : opensInProof g, SiegelCondition c (matrixInProof_68 x.1) →
      ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := by
  unfold subalgebraSubalgebraOpens_2 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · refine ⟨‖expInProof_7 M‖, 0, fun x _ => ?_⟩
      have h : (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)).1 x = expInProof_7 M := rfl
      rw [h, pow_zero, mul_one]
    · refine ⟨1, 1, fun x _ => ?_⟩
      have h : (subalgebraOpens_8 g).1 x = x.1 none := rfl
      rw [h, pow_one, one_mul]
      linarith
    · obtain ⟨C, hC⟩ := normGt p.1 hc
      refine ⟨C, 0, fun x hx => ?_⟩
      rw [subalgebraOpensEqProdCexp, pow_zero, mul_one]
      exact hC _ hx _ _
  | algebraMap r =>
    refine ⟨‖(r : ℂ)‖, 0, fun x _ => ?_⟩
    rw [algebraMapIdentity_615, pow_zero, mul_one]
  | add F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    have h₁' := normBoundInProof_252 h₁ (le_max_left C₁ 0) (le_max_right C₁ 0) (le_max_left D₁ D₂)
    have h₂' := normBoundInProof_252 h₂ (le_max_left C₂ 0) (le_max_right C₂ 0) (le_max_right D₁ D₂)
    refine ⟨max C₁ 0 + max C₂ 0, max D₁ D₂, fun x hx => ?_⟩
    have h : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [h, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁' x hx) (h₂' x hx))
  | mul F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    refine ⟨C₁ * C₂, D₁ + D₂, fun x hx => ?_⟩
    have h : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [h, norm_mul, pow_add]
    calc ‖F.1 x‖ * ‖G.1 x‖ ≤ (C₁ * (1 + ‖x.1 none‖) ^ D₁) * (C₂ * (1 + ‖x.1 none‖) ^ D₂) :=
          mul_le_mul (h₁ x hx) (h₂ x hx) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x hx))
      _ = C₁ * C₂ * ((1 + ‖x.1 none‖) ^ D₁ * (1 + ‖x.1 none‖) ^ D₂) := by ring

end Arithmetic.AbelianHeights
