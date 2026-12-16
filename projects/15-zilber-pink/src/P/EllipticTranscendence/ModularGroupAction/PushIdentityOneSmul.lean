import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I

open scoped MatrixGroups

namespace MatrixGroupsMaxSynthPendingDepthTheory

theorem colIdentityIdentity_10 : colIdentity ![1, 0, 0] ![0, 0, 1] = (2 : ℚ) • ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_9 : colIdentity ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem lamEqMul_7 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (hbrImpl : ∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • sNeMass a c) (h2 : θ ![0, 0, 1] = mu • sNeMass a' c') :
    lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
      θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • matrixInProof_39 a c a' c' := by
  have hZImpl : θ ![0, 1, 0] = (lam * mu * (c * a' - a * c')) • matrixInProof_39 a c a' c' := by
    have hColIdentityIdentity_3 : (2 : ℚ) • θ ![0, 1, 0] = colIdentity (lam • sNeMass a c) (mu • sNeMass a' c') := by
      rw [← map_smul, ← colIdentityIdentity_10, hbrImpl, h1, h2]
    have e : θ ![0, 1, 0] = (1 / 2 : ℚ) • ((2 : ℚ) • θ ![0, 1, 0]) := by
      rw [smul_smul]; norm_num
    rw [e, hColIdentityIdentity_3]
    ext j; fin_cases j <;> simp [colIdentity, sNeMass, matrixInProof_39] <;> ring
  have h3 : θ ![1, 0, 0] = colIdentity (θ ![1, 0, 0]) (θ ![0, 1, 0]) := by rw [← hbrImpl, colIdentityIdentity_9]
  rw [hZImpl, h1] at h3
  have hNeInProof : θ ![1, 0, 0] ≠ 0 := by
    intro h
    have h' := θ.injective (h.trans (map_zero θ).symm)
    have := congrFun h' 0
    simp at this
  rw [h1] at hNeInProof
  have c0 := congrFun h3 0
  have c2 := congrFun h3 2
  simp only [colIdentity, sNeMass, matrixInProof_39, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c0 c2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    apply hNeInProof
    rw [hh.1, hh.2]
    ext j; fin_cases j <;> simp [sNeMass]
  have hW : lam * mu * (c * a' - a * c') ^ 2 = 1 := by
    rcases hac with ha | hc
    · have e : lam * a ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c0
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 ha)) e
      · linarith
    · have e : lam * c ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c2
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 hc)) e
      · linarith
  refine ⟨hW, ?_⟩
  rw [hZImpl]
  have hPolynomialGtAlgebraMap : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  congr 1
  field_simp
  linear_combination hW

end MatrixGroupsMaxSynthPendingDepthTheory

theorem lamInProof_55 : LamColIdentityCondition_2 := by
  intro θ lam mu a c a' c' hbrImpl hl _ h1 h2
  exact MatrixGroupsMaxSynthPendingDepthTheory.lamEqMul_7 θ lam mu a c a' c' hbrImpl hl h1 h2

end JInvariantUnlikelyIntersections.I

namespace JInvariantUnlikelyIntersections.I

open scoped MatrixGroups

namespace MatrixGroupsMaxSynthPendingDepthTheory

theorem singleInProof_39 : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp
theorem singleInProof_32 : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp
theorem singleInProof_41 : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

theorem lamIdentity_60 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (hbrImpl : ∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • sNeMass a c) (h2 : θ ![0, 0, 1] = mu • sNeMass a' c') (z w : ℂ) :
    matrixPowerSeries θ z w =
      (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
        z * ((a : ℂ) - (c : ℂ) * w)) ^ 2 := by
  obtain ⟨hW, hZImpl⟩ := lamEqMul_7 θ lam mu a c a' c' hbrImpl hl h1 h2
  have hPolynomialGtAlgebraMap : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  have hmuImpl : mu = 1 / (lam * (c * a' - a * c') ^ 2) := by
    field_simp; linear_combination hW
  have hWcImpl : ((c * a' - a * c' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hPolynomialGtAlgebraMap
  have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [matrixPowerSeries, overInProof_10, singleInProof_8, Fin.sum_univ_three, singleInProof_39, singleInProof_32, singleInProof_41, h1, h2, hZImpl, hmuImpl]
  simp only [sNeMass, matrixInProof_39, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at hWcImpl hlc ⊢
  field_simp
  ring

theorem colIdentityEqPush (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) :
    colIdentity (push g p) (push g r) =
      ((g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ)) • push g (colIdentity p r) := by
  ext j; fin_cases j <;> simp [colIdentity, push] <;> ring

theorem mulEqOne_73 (g : SL(2, ℤ)) : (g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℚ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem pushIdentity_16 (g h : SL(2, ℤ)) (p : Fin 3 → ℚ) : push (g * h) p = push g (push h p) := by
  ext j; fin_cases j <;> simp [push, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pushEqP (p : Fin 3 → ℚ) : push 1 p = p := by
  ext j; fin_cases j <;> simp [push]

theorem pushEqMul {n : ℕ} (γ' γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) (S0 : Finset (Fin n)) (k : S0) :
    push (γ' k) (overInProof_3 γ P S0 k) = overInProof_3 (γ' * γ) P S0 k := by
  ext j; fin_cases j <;> simp [push, overInProof_3, sNeMass, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end MatrixGroupsMaxSynthPendingDepthTheory

theorem lamLamIdentity : LamColIdentityCondition := by
  intro θ lam mu a c a' c' hbrImpl hl _ h1 h2 z w
  exact MatrixGroupsMaxSynthPendingDepthTheory.lamIdentity_60 θ lam mu a c a' c' hbrImpl hl h1 h2 z w

theorem pushIdentityOneSmul : PushColIdentityCondition := by
  refine ⟨fun g p r => ?_, MatrixGroupsMaxSynthPendingDepthTheory.pushIdentity_16, MatrixGroupsMaxSynthPendingDepthTheory.pushEqP,
    fun n γ' γ P S0 k => MatrixGroupsMaxSynthPendingDepthTheory.pushEqMul γ' γ P S0 k⟩
  rw [MatrixGroupsMaxSynthPendingDepthTheory.colIdentityEqPush, MatrixGroupsMaxSynthPendingDepthTheory.mulEqOne_73, one_smul]

end JInvariantUnlikelyIntersections.I
