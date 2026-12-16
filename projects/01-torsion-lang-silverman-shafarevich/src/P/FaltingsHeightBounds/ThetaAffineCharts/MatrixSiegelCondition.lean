module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

def MatrixSiegelCondition_180 : Prop :=
  ∀ g N : ℕ, 0 < N → 2 ∣ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ y : CharZeroDerivationRankGermData g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (expInProof_9 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • expInProof_9 N τ z

theorem gMemRingHom_2 {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ}
    (hG : ∀ z, eval (expInProof_9 M τ z) G = 0) :
    G ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M := by
  rw [idealMvPolynomial_3, RingHom.mem_ker]
  funext z
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => expInProof_2 M τ z c) G
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ := by
    ext; rfl
  rw [hc] at h
  simpa [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval, expInProof_9, Function.comp_def] using
    h.trans (hG z)

theorem twoPos_2 (argumentInProof_3 : MatrixSiegelCondition_180) : MatrixSiegelCondition_15 := by
  intro g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := argumentInProof_3 g M hM hdvd
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (gMemRingHom_2 hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [expInProof_9] using congrFun hz c

end Arithmetic.AbelianHeights
