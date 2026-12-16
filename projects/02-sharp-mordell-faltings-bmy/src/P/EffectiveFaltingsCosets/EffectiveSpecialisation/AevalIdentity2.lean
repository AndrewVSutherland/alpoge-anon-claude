module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Closed
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open MvPolynomial

theorem aevalIdentity_193 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} {deg : carrierInProof_17 → ℕ}
    (relsInProof : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : MvPolynomialHomogeneousIsData_2 ρ) (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (hzo : z o = 1) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : Arithmetic.AmpleCotangent.Tangent ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) := by
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have hzzImpl : Arithmetic.AmpleCotangent.Tangent ρ z z := by
    refine ⟨hy.1, fun i => ⟨(hy.2 i).1, ?_⟩⟩
    have h := congrArg (aeval z) (relsInProof i).sum_X_mul_pderiv
    simpa [map_sum, (hy.2 i).1] using h
  have hsep : ∑ l, aeval z (ω.c a b l) * z l = 0 :=
    (ω.cardNeOne F z z hzzImpl).2 ⟨1, by simp⟩ a b
  have hglue := ω.glue F z y hy a b o
  rw [hzo, one_pow, one_mul] at hglue
  have hL : ∑ l, aeval z (ω.c a o l) * y l =
      (∑ l, aeval z (ω.c a b l) * y l) / z b ^ (ω.M + 1) := by
    rw [hglue, mul_div_cancel_left₀ _ (pow_ne_zero _ hzb)]
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) * ∑ l, aeval z (ω.c a b l) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).mvPolynomialIdentity_19]
    ring
  rw [hL, hR, hsep, mul_zero, sub_zero]
  field_simp
  rw [one_div, inv_pow, pow_succ]
  field_simp

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
