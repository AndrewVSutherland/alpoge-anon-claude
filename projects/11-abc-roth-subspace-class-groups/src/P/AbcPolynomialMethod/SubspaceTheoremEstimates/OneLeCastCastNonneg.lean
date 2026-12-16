import P.EffectiveHeightBounds.KappaConstants.Kappa2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.MvPolynomialArithmeticCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial _root_.NumberField Arithmetic

theorem oneLeCastCastNonneg : ArithmeticRothCondition_11 := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M hJImpl hD hz hρ hu hM hMJ
  have k1Impl : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hk0Impl : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have J0Impl : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJImpl
  have hkkImpl : k ≤ 5 * k ^ 2 := by nlinarith
  have hJJ : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (hJImpl.trans hJJ) (hD.trans hJJ)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans hkkImpl, fun a => ((hρ i).2.1 a).trans hJJ, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans hkkImpl, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (Arithmetic.intLogHeight (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (Arithmetic.intLogHeight (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (hMJ.trans (mul_le_mul (Nat.cast_le.2 hkkImpl) hJJ J0Impl (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, hPDvdM, hkkImpl.trans_lt hkp, hσ, fun G hG' =>
    hG G (SharpInequalityReduction.arithmeticBound_6 p _ n hkkImpl hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end ExplicitBounds.SubspaceTheorem
