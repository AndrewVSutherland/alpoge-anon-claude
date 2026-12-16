import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

theorem hdiffHchain : ArithmeticCondition_428 := by
  intro hdiff hchain L K _ _ _ _ E p m τ g S hτ hreg
  obtain ⟨t, c, z, hc, hz, hω⟩ := hreg
  choose j hValuationLeOne_2 hjm using fun a e => hchain L K E p τ (z a e) hτ
  obtain ⟨D0Impl, hD0⟩ := (hdiff L E p).1 τ hτ.1
  obtain ⟨ev, logHeightLeFinrank⟩ := (hdiff L E p).2.2 m D0Impl
  have hminImpl : adjugateEqPerm D0Impl τ = 1 := by
    unfold adjugateEqPerm
    rw [show (Matrix.of fun a i => D0Impl a (τ i)) = 1 from by
      ext a i; simp [hD0, Matrix.one_apply]]
    exact Matrix.det_one
  have hT : ev (PiTensorProduct.tprod E fun _ : Fin m => wedgeD L p τ) = 1 := by
    rw [logHeightLeFinrank (fun _ => τ)]; simp [hminImpl]
  have hza : ∀ a, ev (PiTensorProduct.tprod E fun e => wedgeD L p (z a e)) = ∏ e, j a e := by
    intro a
    rw [show (fun e => wedgeD L p (z a e)) = fun e => j a e • wedgeD L p τ from funext (hValuationLeOne_2 a),
      MultilinearMap.map_smul_univ, map_smul, hT, smul_eq_mul, mul_one]
  have key : g = ∑ a, c a * ∏ e, j a e := by
    have h := congrArg ev hω
    simp only [existsSubalgebraAlgebraicIndependent, map_smul, map_sum, hT, hza, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨t, c, z, hc, hz, fun D => ?_⟩
  have hKeyIdentity_15 := congrArg (fun x : E => (x : K)) key
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
    IntermediateField.coe_prod] at hKeyIdentity_15
  simp only [hjm, Finset.prod_mul_distrib]
  rw [hKeyIdentity_15, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end Arithmetic.GeneralTypeModels
