module
public import P.ThetaNullHeights.SymmetricForms.IsWeightedHomogeneousHomogeneous
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm

public theorem offHmono : OffMvPolynomialCondition := by
  intro G E s s' ι _ w T off F _ x hG hS finInfLeD hy hoff hw hx h0
  have hmono : ∀ {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ}, e ≤ e' → Bounded e P → Bounded e' P :=
    fun he hP => ⟨hP.1.trans he, hP.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  have hw' : ∀ l, AlgOfSize (s + s') E.y (w l) := fun l => by
    obtain ⟨H, hH, hb, h⟩ := finInfLeD.2.2 l
    exact ⟨H, hH, hmono (Nat.le_add_right _ _) hb, h⟩
  obtain ⟨H, hH, hb, hzeroImpl⟩ := hS.1.2.2.2.2.2.2.2.2.1 E (s + s') ι w T off hy hw'
    (hmono (Nat.le_add_left _ _) hoff) hw
  exact ⟨H, hH, hmono (hG.powLeSize (i := 1) (by norm_num) le_rfl) hb, hzeroImpl F x hx h0⟩

end Arithmetic.AbelianHeights.ThetaNullHeight
