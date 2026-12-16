module
public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial

theorem coeffHsymm : ArithmeticCondition_344 := by
  intro hframesInProof hRangeIdentity_20 p _ k _ b ρ hρ
  obtain ⟨b₀, hb⟩ : ∃ b₀, b.coeff 0 = b₀ := ⟨_, rfl⟩
  obtain ⟨ρ₀, hOneBound_25⟩ : ∃ ρ₀, ρ.coeff 0 = ρ₀ := ⟨_, rfl⟩
  rw [hOneBound_25] at hρ
  obtain ⟨x, hx⟩ : ∃ x : k[X], C ρ₀⁻¹ * (X - C b₀) = x := ⟨_, rfl⟩
  obtain ⟨hmapImpl, hsymm, hsmulImpl, hRedIdentity_4, -⟩ := hframesInProof p Fact.out k[X]
  have hcomp : (depInProof_6 p (X - 1 : k[X]) 1).comp x = depInProof_6 p (x - 1) 1 := by
    have h := hmapImpl k[X] (compRingHom x) (X - 1) 1
    simp only [coe_compRingHom_apply] at h
    rwa [sub_comp, X_comp, one_comp] at h
  have evalEqNatDegree : C ρ₀ * (x - 1) = X - C b₀ - C ρ₀ := by
    rw [← hx, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρ, C_1, one_mul, mul_one]
  have key : depInProof_6 p (C ρ₀) (C b₀) + depInProof_6 p (X - C b₀ - C ρ₀) (C b₀ + C ρ₀) =
      depInProof_6 p (X - C b₀ - C ρ₀) (C ρ₀) + depInProof_6 p (X - C b₀) (C b₀) := by
    have h := hRedIdentity_4 (C ρ₀) (C b₀) (X - C b₀ - C ρ₀)
    rwa [add_comm (C ρ₀) (C b₀), sub_add_cancel] at h
  have hC : C (depInProof_6 p b₀ ρ₀) = depInProof_6 p (C ρ₀) (C b₀) := by
    rw [hsymm, ← (hframesInProof p Fact.out k).1 k[X] C]
  unfold coeffDep powerSeriesCoeff
  rw [WittVector.add_coeff_zero, (hRangeIdentity_20 p k b ρ).1, hb, hOneBound_25, hx, hcomp, mul_add, ← C_mul,
    mul_div_cancel₀ _ (pow_ne_zero p hρ), C_pow, ← hsmulImpl, evalEqNatDegree, mul_one, C_add, C_add, hC,
    C_add, sub_add_eq_sub_sub X]
  linear_combination key

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
