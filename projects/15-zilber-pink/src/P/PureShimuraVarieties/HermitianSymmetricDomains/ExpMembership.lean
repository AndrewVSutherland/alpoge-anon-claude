import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.PureShimuraVarieties.LieLattices.BallX

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix NormedSpace
variable {n : ℕ} {L : LieLattice n} {𝕂 : Type} [RCLike 𝕂]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (δ : 𝔸)
variable (𝕂) in
theorem continuousGtExp_2 : Continuous fun t : 𝕂 => exp (t • δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const δ t).continuousAt
theorem expIdentity_11 {φ : 𝕂 → 𝔸} (h : ∀ t, HasDerivAt φ (δ * φ t - φ t * δ) t) : exp (-δ) * φ 1 * exp δ = φ 0 := by
  have d : ∀ t : 𝕂, HasDerivAt (fun t : 𝕂 => exp (t • -δ) * φ t * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).fun_mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv
      (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
variable (𝕂) in
include 𝕂 in
theorem expEqOne_5 : exp (-δ) * exp δ = 1 := by
  simpa using expIdentity_11 δ (φ := fun _ : 𝕂 => 1) fun t => (hasDerivAt_const t 1).congr_deriv (by simp)
theorem expIdentity_142 [FiniteDimensional 𝕂 𝔸] (Φ : 𝔸 →ₗ[𝕂] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp δ) * exp δ = Φ 1 := by
  simpa using expIdentity_11 δ (φ := fun t : 𝕂 => Φ (exp (t • δ))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)).congr_deriv (h _)
end

section
open scoped Matrix.Norms.Operator
variable (δ : Matrix (Fin n) (Fin n) 𝕂)
theorem continuousGtExp : Continuous fun t : 𝕂 => exp (t • δ) := continuousGtExp_2 𝕂 δ
theorem expEqOne_2 : exp δ * exp (-δ) = 1 := mul_eq_one_comm.1 (expEqOne_5 𝕂 δ)
variable {δ} in
theorem expIdentity_29 (d : ∀ x, ad L 𝕂 (δ *ᵥ x) = δ * ad L 𝕂 x - ad L 𝕂 x * δ) : MvPolynomialIsHomogeneousCondition L (exp δ) := fun x => by
  have : exp (-δ) * ad L 𝕂 (exp δ *ᵥ x) * exp δ = ad L 𝕂 ((1 : Matrix (Fin n) (Fin n) 𝕂) *ᵥ x) :=
    expIdentity_142 (𝕂 := 𝕂) δ ⟨⟨fun M => ad L 𝕂 (M *ᵥ x), fun _ _ => by rw [add_mulVec, addIdentity_2]⟩, fun _ _ => by
      simp only [smul_mulVec, matrixMapSmulEq, RingHom.id_apply]⟩ fun b => (congrArg _ (mulVec_mulVec x δ b).symm).trans (d _)
  rw [one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, expEqOne_2, one_mul]
end

theorem rangeEqExp (Z : Fin n → 𝕂) : MvPolynomialIsHomogeneousCondition L (exp (ad L 𝕂 Z)) := expIdentity_29 (mulIdentity_3 Z)

theorem expMembership {J₀ y : Fin n → ℝ} (Z : Fin n → ℝ) (hy : y ∈ hermitianDomain L J₀) : exp (ad L ℝ Z) *ᵥ y ∈ hermitianDomain L J₀ := by
  have c : Continuous fun t : ℝ => exp (t • ad L ℝ Z) *ᵥ y := (continuousGtExp _).matrix_mulVec continuous_const
  have := (isPreconnected_range c).subset_connectedComponentIn (x := y) (F := pts L) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← matrixMapSmulEq]
    exact (rangeEqExp _).pts (expEqOne_2 _) (connectedComponentIn_subset _ _ hy))
  rw [hermitianDomain, connectedComponentIn_eq hy]
  exact this ⟨1, by simp⟩

theorem expMembership_2 (D : Dt) (Z : MatrixMvPolynomialCondition D.n ℝ) : N.IsUnitCondition D (exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, exp (ad D.L ℝ Z) *ᵥ y ∈ D.X :=
  ⟨⟨isUnit_det_of_right_inverse (expEqOne_2 _), rangeEqExp Z⟩, fun _ => expMembership Z⟩

end PureShimura.L
