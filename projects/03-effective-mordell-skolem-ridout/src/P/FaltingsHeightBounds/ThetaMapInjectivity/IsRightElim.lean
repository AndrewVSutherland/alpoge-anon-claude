import P.EffectiveAbelianVarieties.QExpansionSystems.OnePosFactorial
import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition5
import P.FaltingsHeightBounds.ThetaMapInjectivity.DifferentiableGt

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

private theorem derivEqFderiv_3 {g : ℕ} {f : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hf : DifferentiableAt ℂ f z) (j : Fin g) :
    deriv (fun t : ℂ => f (z + Pi.single j t)) 0 = fderiv ℂ f z (Pi.single j 1) := by
  have hLogBound_36 : (fun t : ℂ => z + Pi.single j t) = fun t => z + t • (Pi.single j 1 : Fin g → ℂ) := by
    funext t
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hd : HasDerivAt (fun t : ℂ => z + Pi.single j t) (Pi.single j 1) 0 := by
    rw [hLogBound_36]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin g → ℂ)).const_add z
  have hz : z + Pi.single j (0 : ℂ) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + Pi.single j (0 : ℂ)) := by
    rw [hz]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hd).deriv

private theorem powIdentity_179 {g M : ℕ} (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) (hτ : SiegelImpl τ) :
    ExplicitAbelianVarieties.inrInl_10 M I (τ, z) =
      matrixElim M τ z I / (2 * Real.pi * Complex.I) ^ g := by
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have hmat : (of fun s t : Option (Fin g) =>
      ExplicitAbelianVarieties.inlIsRight M (τ, z) (.inr (I s)) (.inl (t.elim (.inl true) .inr))) =
      (of fun s t : Option (Fin g) => t.elim (expInProof_2 M τ z (I s)) fun j =>
        fderiv ℂ (fun w => expInProof_2 M τ w (I s)) z (Pi.single j 1)) *
        diagonal (fun t : Option (Fin g) => t.elim 1 fun _ => c⁻¹) := by
    ext s t
    rw [mul_diagonal]
    cases t with
    | none => simp [ExplicitAbelianVarieties.inlIsRight, ExplicitAbelianVarieties.elimInProof_22]
    | some j =>
      have hdiff := differentiableGt_2 g M τ (I s) hτ z
      simp only [of_apply, Option.elim_some]
      rw [ExplicitAbelianVarieties.inlIsRight]
      simp only [ExplicitAbelianVarieties.elimInProof_22, Sum.elim_inr]
      rw [derivEqFderiv_3 hdiff j, div_eq_mul_inv]
  unfold ExplicitAbelianVarieties.inrInl_10 matrixElim
  rw [hmat, det_mul, det_diagonal, Fintype.prod_option]
  simp [Finset.prod_const, div_eq_mul_inv]

theorem isRightElim_2 : ArithmeticAbelianHeightsCondition_31 := by
  intro g
  obtain ⟨N, hN, h⟩ := ExplicitAbelianVarieties.onePosFactorial g
  refine ⟨N, hN, fun M hM hd I => ?_⟩
  obtain ⟨q, hq, hrel⟩ := (h M hM hd).2.1 I
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  have hx : (fun r : ExplicitAbelianVarieties.IsRightCarrier_2 g M =>
      ((if r.isRight then t else s : ℂˣ) : ℂ) * ExplicitAbelianVarieties.elimInProof_22 M (τ, z) r) =
      Sum.elim (fun c => (s : ℂ) * expInProof M τ c)
        (fun c => (t : ℂ) * expInProof_2 M τ z c) := by
    funext r
    cases r <;> simp [ExplicitAbelianVarieties.elimInProof_22]
  have key := hrel ((τ, z), s, t) hτ
  simp only at key
  rw [hx, powIdentity_179 I z hτ] at key
  exact key

end Arithmetic.AbelianHeights
