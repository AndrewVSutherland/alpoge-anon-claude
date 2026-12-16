module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition2
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open UpperHalfPlane ModularForm MvPolynomial
open scoped MatrixGroups

namespace ModularFormMvPolynomialCondition_2

noncomputable def modularFormInProof_2 (a b : ℕ) : ModularForm 𝒮ℒ ((4 * a + 6 * b : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring) ((E₄.pow a).mul (E₆.pow b))

theorem modularFormEqPow_2 (a b : ℕ) (τ : ℍ) : modularFormInProof_2 a b τ = E₄ τ ^ a * E₆ τ ^ b := by
  simp [modularFormInProof_2, mcast_apply]

theorem qExpansionEqOne (a b : ℕ) : (qExpansion 1 (modularFormInProof_2 a b)).coeff 0 = 1 := by
  have h4 : (qExpansion 1 E₄).coeff 0 = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have h6Impl : (qExpansion 1 E₆).coeff 0 = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩
  rw [modularFormInProof_2, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow] at h4 h6Impl ⊢
  simp [h4, h6Impl]

theorem mvPolynomialIsWeightedHomogeneous_2 (a b : ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous ![4, 6] (4 * a + 6 * b) := by
  have hp : ∀ (i : Fin 2) (n : ℕ),
      (X i ^ n : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous ![4, 6] (n * ![4, 6] i) := by
    intro i n
    induction n with
    | zero => simpa using isWeightedHomogeneous_one ℂ ![4, 6]
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact ih.mul (isWeightedHomogeneous_X ℂ ![4, 6] i)
  have h := (hp 0 a).mul (hp 1 b)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  convert h using 1
  ring

theorem isWeightedHomogeneous_25 {Q : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hQ : Q.IsWeightedHomogeneous ![4, 6] n) :
    (C (1 / 1728) * (X 0 ^ 3 - X 1 ^ 2) * Q).IsWeightedHomogeneous ![4, 6] (12 + n) := by
  have h3 := mvPolynomialIsWeightedHomogeneous_2 (a := 3) (b := 0)
  have h2 := mvPolynomialIsWeightedHomogeneous_2 (a := 0) (b := 2)
  simp only [pow_zero, mul_one, one_mul] at h3 h2
  have hD : (C (1 / 1728) * (X 0 ^ 3 - X 1 ^ 2) : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous
      ![4, 6] 12 := by
    have hsub : (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous ![4, 6] 12 := by
      rw [← mem_weightedHomogeneousSubmodule] at h3 h2 ⊢
      exact Submodule.sub_mem _ h3 h2
    simpa using (isWeightedHomogeneous_C ![4, 6] (1 / 1728 : ℂ)).mul hsub
  exact hD.mul hQ

theorem aevalEqPolynomial_3 (w : ℕ) (f : ModularForm 𝒮ℒ w) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P.IsWeightedHomogeneous ![4, 6] w ∧
      ∀ τ, f τ = eval ![E₄ τ, E₆ τ] P := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  rcases Nat.even_or_odd w with logHeightLeFinrank | hodd
  swap
  · have hf : f = 0 := levelOne_odd_weight_eq_zero ((Int.odd_coe_nat w).mpr hodd) f
    exact ⟨0, isWeightedHomogeneous_zero ℂ _ _, fun τ => by simp [hf]⟩
  by_cases h0 : w = 0
  · subst h0
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
    exact ⟨C c, isWeightedHomogeneous_C _ _, fun τ => by simp [hc]⟩
  by_cases h2 : w = 2
  · subst h2
    have hf : f = 0 := rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f
    exact ⟨0, isWeightedHomogeneous_zero ℂ _ _, fun τ => by simp [hf]⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, 4 * a + 6 * b = w := by
    have := Nat.even_iff.mp logHeightLeFinrank
    by_cases h4 : w % 4 = 0
    · exact ⟨w / 4, 0, by omega⟩
    · exact ⟨(w - 6) / 4, 1, by omega⟩
  obtain ⟨g, hg⟩ := sub_smul_isCuspForm f (modularFormInProof_2 a b) (qExpansionEqOne a b)
  set c := (qExpansion 1 f).coeff 0
  have hLamBound_5 : ∀ τ, g τ = f τ - c * (E₄ τ ^ a * E₆ τ ^ b) := fun τ => by
    rw [← modularFormEqPow_2]
    exact congrArg (fun F : ModularForm 𝒮ℒ _ => F τ) hg
  set q := CuspForm.discriminantEquiv g
  have hfτ : ∀ τ, f τ = c * (E₄ τ ^ a * E₆ τ ^ b) + (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 * q τ := fun τ => by
    rw [← discriminant_eq_E₄_cube_sub_E₆_sq, discriminant_mul_discriminantEquiv_apply, hLamBound_5]
    ring
  have hm := (isWeightedHomogeneous_C ![4, 6] c).mul (mvPolynomialIsWeightedHomogeneous_2 a b)
  rw [zero_add] at hm
  by_cases h12 : 12 ≤ 4 * a + 6 * b
  · obtain ⟨Q, hQ, hqQ⟩ := ih (4 * a + 6 * b - 12) (by omega)
      (ModularForm.mcast (by push_cast; omega) q)
    refine ⟨C c * (X 0 ^ a * X 1 ^ b) + C (1 / 1728) * (X 0 ^ 3 - X 1 ^ 2) * Q, ?_, fun τ => ?_⟩
    · have hD := isWeightedHomogeneous_25 hQ
      rw [show 12 + (4 * a + 6 * b - 12) = 4 * a + 6 * b by omega] at hD
      exact hm.add hD
    · rw [hfτ τ, show q τ = _ from hqQ τ]
      simp only [map_add, map_mul, map_sub, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
  · have hq : ⇑q = 0 := ModularFormClass.levelOne_neg_weight_eq_zero
      (show ((4 * a + 6 * b : ℕ) : ℤ) - 12 < 0 by push_cast; omega) q
    refine ⟨C c * (X 0 ^ a * X 1 ^ b), hm, fun τ => ?_⟩
    rw [hfτ τ, hq]
    simp

end ModularFormMvPolynomialCondition_2

theorem oneMemStrictPeriodsSL : ModularFormMvPolynomialCondition_2 := ModularFormMvPolynomialCondition_2.aevalEqPolynomial_3

end Arithmetic.Variants.ModularFormHeights
