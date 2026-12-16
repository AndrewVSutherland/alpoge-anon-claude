import Mathlib
import P.PureShimuraBounds.ZariskiClosureBounds.ContainsSpecialLinearDetCondition
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries
open Polynomial

theorem fixInProof {R R' : ℕ} (l : R ≤ R') {z : ℂ} (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition R' z := by
  obtain ⟨P, p0, d, c, e⟩ := h
  exact ⟨P, p0, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩

theorem ackLtAckRightLe_3 (R : ℕ) : A 1 R ≤ A 9 R := by
  have h : id ≤ ack 6 := fun x => (lt_ack_right 6 x).le
  have := Function.id_le_iterate_of_id_le h 8 (A 1 R)
  simpa [A, ← Function.iterate_add_apply] using this

theorem forAllDataDetIdentity_4 : ContainsSpecialLinearMulIdentity := by
  intro R a b hR ha hb
  obtain ⟨-, -, ζ, hζ, -, -, hq, -⟩ := PureShimuraBounds.K.ForAllDataInProof.detIdentity_2 R {a, b} hR (by
    rintro z (rfl | rfl)
    · exact ha
    · simpa using hb)
  refine ⟨ζ, fixInProof (ackLtAckRightLe_3 R) hζ, fun σ hσ => ?_⟩
  have fix : ∀ z ∈ ({a, b} : Set ℂ), σ z = z := fun z m => by
    obtain ⟨q, -, -, e⟩ := hq z m
    rw [← e, PureShimura.SpecialPointFrobenius.polynomialIdentity_3 σ ζ q, hσ]
  exact ⟨fix a (by simp), fix b (by simp)⟩

end PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries
