module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities2
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.AlgebraMapRoots

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.PolynomialAbcCorollaries

namespace CastRingHomSeparableCondition_29

theorem mvPolynomialIdentity_190 (f : ℤ[X]) (c : ℚ) (z : ℂ) :
    aeval z ((f.map (Int.castRingHom ℚ)).comp (X + C c)) = aeval (z + (c : ℂ)) f := by
  rw [aeval_comp]
  have e : f.map (Int.castRingHom ℚ) = f.map (algebraMap ℤ ℚ) := rfl
  rw [e, aeval_map_algebraMap]
  simp

theorem isCoprimeCastRingHom_2 (hR : CoeffAevalCondition_2) {f : ℤ[X]} {H : ℕ} (hf : f ≠ 0)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {s t : ℤ} (hst : ((2 * H + 2 : ℕ) : ℤ) < |s - t|) :
    IsCoprime ((f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)))
      ((f.map (Int.castRingHom ℚ)).comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  rw [mvPolynomialIdentity_190, mvPolynomialIdentity_190] at h
  have hs := hR f H hf hH _ h.1
  have ht := hR f H hf hH _ h.2
  have e : (z + (((s : ℚ)) : ℂ)) - (z + (((t : ℚ)) : ℂ)) = ((s - t : ℤ) : ℂ) := by push_cast; ring
  have hle : ‖((s - t : ℤ) : ℂ)‖ ≤ 2 * (H : ℝ) + 2 := by
    rw [← e]
    calc _ ≤ ‖z + (((s : ℚ)) : ℂ)‖ + ‖z + (((t : ℚ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Complex.norm_intCast] at hle
  have hst' : (2 * (H : ℝ) + 2) < |((s - t : ℤ) : ℝ)| := by exact_mod_cast hst
  linarith

end CastRingHomSeparableCondition_29

theorem neZeroPolynomial (hR : CoeffAevalCondition_2) : CastRingHomSeparableCondition_29 := by
  intro f H hf hH S hS
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  rw [CastRingHomSeparableCondition_16.subalgebraEndEqCastRingHom]
  exact separable_prod' (fun s hs t ht hNeInProof => CastRingHomSeparableCondition_29.isCoprimeCastRingHom_2 hR rEqZero hH (hS s hs t ht hNeInProof))
    (fun s _ => CastRingHomSeparableCondition_16.separableInProof_2 hf _)

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
