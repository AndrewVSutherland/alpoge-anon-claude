import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem matrixMean_2 : ArithmeticCondition_228 := by
  intro hA L Ω _ _ _ t hb N N' b
  have matrixInProof_89 := hA.mean L Ω t hb
  refine ⟨?_, fun e u ζ γ h k n c hc hn => ?_⟩
  · obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := matrixInProof_89.valuationIdentity_2 N b
    obtain ⟨e, u, ζ, γ, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, -⟩ := matrixInProof_89.powDvdIdeal N N' b w hw hwu
    have : e * logLeNatAbs (b.1 u) = b.mvPolynomialIdentity N := by rw [← hwu, ← h2, map_pow, subEqCard_2]
    exact ⟨e, u, ζ, γ, h1, h3, ⟨pos_of_mul_pos_right (this ▸ hu) (Nat.cast_nonneg e), this⟩, h4, h5, h6Impl, h7, h8Impl⟩
  have hL : ∀ (g : Ω ≃ₐ[N.1] Ω) (x : L), g (algebraMap L Ω x) = algebraMap L Ω x := fun g x =>
    g.commutes ⟨_, N.1.algebraMap_mem (algebraMap L _ x)⟩
  have hk : ∀ k : ℕ, (∀ a, b.1 ((γ ^ k) a) = b.1 a) ∧ (γ ^ k) u = algebraMap L Ω (ζ ^ k) * u := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨fun a => by rw [pow_succ', AlgEquiv.mul_apply, ← h.atTopAlgebraMap, ih.1], ?_⟩
      rw [pow_succ', AlgEquiv.mul_apply, ih.2, map_mul, hL, h.powIdentity_48, pow_succ, map_mul, mul_assoc]
  have hu : u ≠ 0 := by
    rintro rfl
    simpa [logLeNatAbs] using h.size.1
  have hunImpl := pow_ne_zero n hu
  have h0 := (Valuation.ne_zero_iff b.1).2 hc
  have h0Impl := (Valuation.ne_zero_iff b.1).2 hunImpl
  rw [← subEqCard_2, ← map_pow] at hn
  have h1 : b.1 (c / u ^ n) = 1 := by
    rw [map_div₀, le_antisymm ((iffUnfoldNegLeNegIff h0Impl h0).1 hn.ge) ((iffUnfoldNegLeNegIff h0 h0Impl).1 hn.le), div_self h0Impl]
  obtain ⟨a, rfl⟩ : ∃ a, c = a * u ^ n := ⟨c / u ^ n, by field_simp⟩
  rw [mul_div_cancel_right₀ _ hunImpl] at h1
  have ha : a ≠ 0 := left_ne_zero_of_mul hc
  obtain ⟨x, hx⟩ := matrixInProof_89.residue b a h1.le
  have e1 : (γ ^ k) (a * u ^ n) / (a * u ^ n) - algebraMap L Ω (ζ ^ (k * n)) =
      algebraMap L Ω (ζ ^ (k * n)) * (((γ ^ k) (a - algebraMap L Ω x) - (a - algebraMap L Ω x)) / a) := by
    rw [map_mul, map_pow, (hk k).2, map_sub, hL, pow_mul, map_pow _ _ n, mul_pow]
    field_simp
    ring
  rw [e1, map_mul, map_div₀, h1, div_one]
  exact mul_lt_one_of_nonneg_of_lt_one_right (b.algebraMapLeOne_2 _) zero_le
    (b.1.map_sub_lt (((hk k).1 _).trans_lt hx) hx)

end Arithmetic.FunctionFieldCurves.AutomorphismAge
