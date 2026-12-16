import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct
import P.EllipticTranscendence.UnlikelyIntersections.CoefficientNorm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.HeightInequalities.IsAlgebraicIffIsIntegralFiniteTheory

open IntermediateField

noncomputable section

theorem affineHeightBound_23 (u v : ℂ) (hu : IsAlgebraic ℚ u) (hvImpl : IsAlgebraic ℚ v) :
    IsogenyEstimates.affineHeightImpl (u * v) ≤ IsogenyEstimates.affineHeightImpl u + IsogenyEstimates.affineHeightImpl v := by
  have hu' : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu
  have hv' : IsIntegral ℚ v := isAlgebraic_iff_isIntegral.mp hvImpl
  have hIsIntegralEqBy_3 : ∀ x ∈ ({u, v} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | hx
    · exact hu'
    · rw [Set.mem_singleton_iff.mp hx]; exact hv'
  haveI : Finite ({u, v} : Set ℂ) := ((Set.finite_singleton v).insert u).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ ({u, v} : Set ℂ)) := finiteDimensional_adjoin hIsIntegralEqBy_3
  haveI : NumberField (adjoin ℚ ({u, v} : Set ℂ)) := {}
  let u' : adjoin ℚ ({u, v} : Set ℂ) := ⟨u, subset_adjoin ℚ _ (Set.mem_insert u _)⟩
  let v' : adjoin ℚ ({u, v} : Set ℂ) :=
    ⟨v, subset_adjoin ℚ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have h1 : IsogenyEstimates.affineHeightImpl u = Height.logHeight₁ u' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    IsogenyEstimates.G.IsUnitAbsMulHeightTheory.affineHeightEqLogHeight_3 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) u'
  have h2 : IsogenyEstimates.affineHeightImpl v = Height.logHeight₁ v' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    IsogenyEstimates.G.IsUnitAbsMulHeightTheory.affineHeightEqLogHeight_3 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) v'
  have h3 : IsogenyEstimates.affineHeightImpl (u * v) = Height.logHeight₁ (u' * v') /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    IsogenyEstimates.G.IsUnitAbsMulHeightTheory.affineHeightEqLogHeight_3 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) (u' * v')
  have hd : (0 : ℝ) < (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') hd.le

end

end UnlikelyIntersections.HeightInequalities.IsAlgebraicIffIsIntegralFiniteTheory

namespace UnlikelyIntersections.HeightInequalities

theorem isAlgebraicIffIsIntegral : UnlikelyIntersections.HeightInequalities.IsAlgebraicAffineHeightCondition_2 :=
  fun u v hu hvImpl => UnlikelyIntersections.HeightInequalities.IsAlgebraicIffIsIntegralFiniteTheory.affineHeightBound_23 u v hu hvImpl

end UnlikelyIntersections.HeightInequalities
