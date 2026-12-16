module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.WithoutComplexMultiplication
public import P.EllipticGaloisImages.WeilRepresentationForms.DerivEval

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImage.E1Impl
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem withLpIdentity (X Y : matrixZMod_2 p) : zMod_12 X Y = (X + Y).det - X.det - Y.det := by
  simp only [zMod_12, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Matrix.add_apply]
  ring

theorem zModIdentity_208 (X Y : matrixZMod_2 p) : zMod_12 X Y = zMod_12 Y X := by
  rw [withLpIdentity, withLpIdentity, add_comm]; ring

theorem addIdentity_182 (X X' Y : matrixZMod_2 p) : zMod_12 (X + X') Y = zMod_12 X Y + zMod_12 X' Y := by
  simp [zMod_12, add_mul]

theorem iffZMod (U : Sub p) (X : matrixZMod_2 p) : NegZeroBoxCondition U (-X) ↔ NegZeroBoxCondition U X := by
  simp [NegZeroBoxCondition, zMod_12]

theorem zModEqFinrank (U : Sub p) (Y : matrixZMod_2 p) :
    ∑ X, (if X ∈ U then ZMod.stdAddChar (-zMod_12 X Y) else 0) =
      if NegZeroBoxCondition U Y then (p : ℂ) ^ finrank (ZMod p) U else 0 := by
  split_ifs with h
  · have e : ∀ X, (if X ∈ U then ZMod.stdAddChar (-zMod_12 X Y) else 0) = if X ∈ U then (1 : ℂ) else 0 := by
      intro X
      split_ifs with hX
      · rw [zModIdentity_208, h X hX]; simp
      · rfl
    simp only [e, Finset.sum_boole]
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := U)
    rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  · simp only [NegZeroBoxCondition, not_forall] at h
    obtain ⟨Z, hZImpl, hNeInProof⟩ := h
    have h1 : ZMod.stdAddChar (-zMod_12 Z Y) ≠ 1 := by
      intro h
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h
      exact hNeInProof (by rw [zModIdentity_208]; exact neg_eq_zero.1 (ZMod.injective_stdAddChar h))
    have h2 := Equiv.sum_comp (Equiv.addLeft Z)
      fun X => (if X ∈ U then ZMod.stdAddChar (-zMod_12 X Y) else 0)
    simp only [Equiv.coe_addLeft, U.add_mem_iff_right hZImpl, addIdentity_182, neg_add, AddChar.map_add_eq_mul,
      ← mul_ite_zero, ← Finset.mul_sum] at h2
    by_contra h3
    exact h1 (mul_right_cancel₀ h3 (h2.trans (one_mul _).symm))

def mvPolynomialEqAeval (t : ℝ) (ht : 0 < t) : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simpa using ht)

theorem powIdentity_489 (t : ℝ) (ht : 0 < t) : (mvPolynomialEqAeval t ht : ℂ) ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
  simp [mvPolynomialEqAeval, mul_pow]

omit [Fact p.Prime] in
theorem periodicEqExp_6 (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Function.Periodic.qParam p (mvPolynomialEqAeval t ht) ^ m = ((exp (-2 * π * m * t / p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  simp only [mvPolynomialEqAeval, UpperHalfPlane.coe_mk]
  push_cast
  linear_combination (2 * π * m * t / p : ℂ) * Complex.I_sq

theorem modularGroupEqInvPos (t : ℝ) (ht : 0 < t) : ModularGroup.S • mvPolynomialEqAeval t ht = mvPolynomialEqAeval t⁻¹ (inv_pos.2 ht) := by
  rw [UpperHalfPlane.modular_S_smul]
  ext1
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [mvPolynomialEqAeval, UpperHalfPlane.coe_mk]
  push_cast
  apply inv_eq_of_mul_eq_one_right
  field_simp
  simp

def expInProof_15 (y m : ℕ) : ℝ := exp (-2 * π * m / √y)
def wbImpl (p i y m : ℕ) : ℝ := y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2)

theorem hNeBoundedDegree {G : matrixZMod_2 p → ℍ → ℂ} {g : ℕ → matrixZMod_2 p → ℂ} (hG : ZModDetCondition_3 G g) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    ∃ s, HasSum (fun m => (expInProof_15 y m : ℂ) * ∑ X, if X ∈ U then g m X else 0) s ∧
      HasSum (fun m => (wbImpl p i y m : ℂ) * ∑ X, if NegZeroBoxCondition U X then g m X else 0) (-s) := by
  obtain ⟨hexpImpl, -, hS⟩ := hG
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : 0 < √(y : ℝ) := sqrt_pos.2 hy0
  have ht : 0 < √(y : ℝ) / p := by positivity
  have key : ∀ (S : matrixZMod_2 p → Prop) t (ht : 0 < t), HasSum
      (fun m : ℕ => ((exp (-2 * π * m * t / p) : ℝ) : ℂ) * ∑ X, if S X then g m X else 0)
      (∑ X, if S X then G X (mvPolynomialEqAeval t ht) else 0) := fun S t ht => by
    simp only [Finset.mul_sum]
    refine hasSum_sum fun X _ => ?_
    split_ifs
    · have h := (hexpImpl X).2 (mvPolynomialEqAeval t ht)
      simp only [pow_zero, one_mul, periodicEqExp_6] at h
      simpa only [mul_comm] using h
    · simp [hasSum_zero]
  refine ⟨_, by
    convert key (· ∈ U) _ (inv_pos.2 ht) using 4 with m
    unfold expInProof_15
    congr 1
    field_simp, ?_⟩
  have h := (key (NegZeroBoxCondition U) _ ht).mul_left ((y / p ^ (4 - i) : ℝ) : ℂ)
  convert h using 1
  · funext m
    rw [← mul_assoc, ← Complex.ofReal_mul]
    unfold wbImpl
    congr 4
    field_simp
  · have hX : ∀ X, (if X ∈ U then G X (mvPolynomialEqAeval _ (inv_pos.2 ht)) else 0) = (mvPolynomialEqAeval _ ht : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
        ∑ Y, (if X ∈ U then ZMod.stdAddChar (-zMod_12 X Y) else 0) * G Y (mvPolynomialEqAeval _ ht)) := fun X => by
      rw [← modularGroupEqInvPos _ ht, hS]
      split_ifs <;> simp
    simp only [hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, zModEqFinrank, hU]
    simp only [powIdentity_489, div_pow, sq_sqrt hy0.le, ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have e : (p : ℂ) ^ 4 = p ^ i * p ^ (4 - i) := by rw [← pow_add]; congr 1; omega
    generalize (∑ X : matrixZMod_2 p, if NegZeroBoxCondition U X then G X (mvPolynomialEqAeval _ ht) else 0) = z
    push_cast
    field_simp
    rw [e]; ring

end
end LargeGaloisImage.E1Impl
