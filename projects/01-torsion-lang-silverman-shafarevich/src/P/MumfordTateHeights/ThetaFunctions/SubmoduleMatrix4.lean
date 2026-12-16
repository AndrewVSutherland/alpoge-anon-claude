import Mathlib
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false

namespace ThetaFunctions
open Matrix Complex

private lemma singleIdentity_9 (a b : ℝ) : eeImpl (a + b) = eeImpl a * eeImpl b := by
  simp only [eeImpl, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma subringIdentityIdentity_10 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    subringIdentity E (x + y) z = subringIdentity E x z + subringIdentity E y z := by
  simp [subringIdentity, add_dotProduct]

private lemma subringIdentityIdentity_15 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    subringIdentity E x (y + z) = subringIdentity E x y + subringIdentity E x z := by
  simp [subringIdentity, mulVec_add, dotProduct_add]

private lemma subringIdentityGt {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => subringIdentity E y p := by
  unfold subringIdentity
  fun_prop

private lemma continuousInProof_76 : Continuous eeImpl := by
  unfold eeImpl
  fun_prop

private lemma symIdentity_6 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : subringInProof_7 E y (subringInProof_7 E z f) = eeImpl (subringIdentity E z y / 2) • subringInProof_7 E (y + z) f := by
  funext p
  simp only [subringInProof_7, Pi.smul_apply, smul_eq_mul, subringIdentityIdentity_15, subringIdentityIdentity_10]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← singleIdentity_9, ← singleIdentity_9]
  congr 2
  ring

private lemma subringInProof_396 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : OpensDifferentiableAtToMulData E J f) : OpensDifferentiableAtToMulData E J (subringInProof_7 E y f) where
  cont := by
    have h1 := (continuousInProof_76.comp ((subringIdentityGt E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  existsNeZeroInjective q w := by
    rw [symIdentity_6]
    have h := (hf.existsNeZeroInjective (q + y) w).const_mul (eeImpl (subringIdentity E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma elimGt_7 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, OpensDifferentiableAtToMulData E J (f i)) : OpensDifferentiableAtToMulData E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  existsNeZeroInjective q w := by
    have h : (fun t : ℂ => subringInProof_7 E q (fun p => ∑ i, ξ i * f i p) (integralBound J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * detIdentity E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (subringInProof_7 E q (f i) (integralBound J t w) * exp ((Real.pi * ‖t‖ ^ 2 * detIdentity E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [subringInProof_7, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).existsNeZeroInjective q w).const_mul _

theorem submoduleMatrix_30 : submoduleMatrix_10 := by
  intro ι _ _ E J
  exact ⟨symIdentity_6 E, fun y f hf => subringInProof_396 E J y f hf, fun r ξ f hf => elimGt_7 E J r ξ f hf⟩

end ThetaFunctions
