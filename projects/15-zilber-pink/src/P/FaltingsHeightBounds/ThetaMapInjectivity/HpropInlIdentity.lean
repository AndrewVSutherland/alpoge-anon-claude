import P.FaltingsHeightBounds.ThetaMapInjectivity.LtOfLeOfLtMulLeMulLeft
import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition4

namespace Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

open Complex Matrix ThetaCharacteristics.K ExplicitAbelianVarieties

variable {g : ℕ}

theorem addEqArithmetic (τ : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    mapsToIdentity τ (a + (2 : ℝ) • weierstrassPIdentity l) = mapsToIdentity τ a + (2 : ℂ) • Arithmetic.AbelianHeights.toAffinePoint_3 τ l.1 l.2 := by
  funext i
  simp only [mapsToIdentity, ofRealIdentity, weierstrassPIdentity, Arithmetic.AbelianHeights.toAffinePoint_3, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

theorem hpropInlIdentity : MatrixSiegelCondition_9 := by
  intro g τ z z' hτ hprop
  have h : subringMvPolynomial τ := hτ
  obtain ⟨a, rfl⟩ := zIdentity_30 h z
  obtain ⟨a', rfl⟩ := zIdentity_30 h z'
  obtain ⟨κ, hκ, e⟩ := hprop
  have mulMemOfReal (b : V (Fin g)) : inlIdentity 2 τ ((2 : ℝ)⁻¹ • b) = valuationIdentity_4 2 τ b := funext fun t => by
    rw [valuationIdentityEqIntermediate h, ThetaCharacteristics.K.inlIdentity, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have key : inlIdentity 2 τ ((2 : ℝ)⁻¹ • a') = (ex (ofRealIdentity a'.1 ⬝ᵥ mapsToIdentity τ a') * κ *
      (ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity τ a))⁻¹) • inlIdentity 2 τ ((2 : ℝ)⁻¹ • a) := by
    rw [mulMemOfReal, mulMemOfReal]
    funext c
    have e' := congrFun e c
    simp only [Arithmetic.AbelianHeights.expInProof_9, Pi.smul_apply, smul_eq_mul] at e' ⊢
    rw [belowEqIsLeft h, belowEqIsLeft h, e', sub_eq_add_neg, sub_eq_add_neg, addEqMul_2, addEqMul_2]
    field_simp [valueNeZero_7]
  obtain ⟨l, hl⟩ := h.injectiveInlIdentity key
  refine ⟨l.1, l.2, ?_⟩
  have ha' : a' = a + (2 : ℝ) • weierstrassPIdentity l := by
    have := congrArg (fun v : V (Fin g) => (2 : ℝ) • v) hl
    simpa only [smul_add, smul_inv_smul₀ (two_ne_zero' ℝ)] using this
  rw [ha', addEqArithmetic]

end Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory
