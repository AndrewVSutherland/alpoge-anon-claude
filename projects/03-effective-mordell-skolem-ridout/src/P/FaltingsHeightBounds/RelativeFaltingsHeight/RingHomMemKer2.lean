module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ} {L : Type} [Field L]

private theorem evalIff_53 (j : L →+* ℂ)
    (f : CharZeroDerivationRankGermData g M → (Fin g → ℂ) → ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) f P = 0 ↔
      ∀ z, eval (fun c => f c z) (P.map j) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun z => ?_
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) f P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) = j := RingHom.ext fun _ => rfl
  rw [h3] at h2
  rw [MvPolynomial.eval_map]
  exact Iff.of_eq (congrArg (· = 0) h2)

theorem ringHomMemKer_2 : MatrixMvPolynomialCondition_21 := by
  intro g M L _ i s φ τ τ' σ ε hφ hrel
  have hmapImpl : ((φ : ℂ →+* ℂ)).comp i = s := RingHom.ext hφ
  refine ⟨?_, ?_⟩
  · ext P
    simp only [idealMvPolynomial_3, idealMvPolynomial_7, RingHom.mem_ker]
    rw [evalIff_53, evalIff_53, hrel, MvPolynomial.map_map,
      hmapImpl]
    rfl
  · intro y infinitePlaceInProof κ₁ h0 h1
    funext c
    have hc := congrFun h1 c
    rw [h0] at hc
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ] at hc ⊢
    rw [hc]
    ring

end Arithmetic.AbelianHeights
