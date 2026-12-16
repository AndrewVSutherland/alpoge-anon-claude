module
public import P.ThetaIntegralModels.UniformCechExactness.BaseChange

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial

variable (B : Type*) [CommRing B]

def rankTwist : RankTwistDiffVertexData (Fin 1) B where
  rank j := if j ≤ 1 then 1 else 0
  twist j _ := j
  diff j := Matrix.of fun _ _ => if j = 0 then X 0 else 0
  homogeneous j k l h := by
    by_cases hj : j = 0
    · subst hj
      exact ⟨1, by simp, by simpa using isHomogeneous_X B (0 : Fin 1)⟩
    · exact absurd (by simp [hj]) h
  diff_mul_diff j := Matrix.ext fun k l => by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp

theorem rankTwistNeZero [Nontrivial B] :
    (rankTwist B).diff 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by simp [rankTwist]⟩)
    ⟨0, by simp [rankTwist]⟩
  simp [rankTwist, X_ne_zero] at this

def addMonoidAlgebraSingle_7 : Finset (Fin 1) → Unit → addMonoidAlgebra_2 (Fin 1) B :=
  fun J _ => if J = {0} then AddMonoidAlgebra.single (fun _ => -1) 1 else 0

theorem valueNeZero_588 [Nontrivial B] :
    CardEqCardRenamingZIdentityVertex 1 (addMonoidAlgebraSingle_7 B) ∧ addMonoidAlgebraSingle_7 B {0} () ≠ 0 := by
  refine ⟨⟨fun J hJImpl => ?_, fun J l a ha i hi => ?_⟩, by simp [addMonoidAlgebraSingle_7]⟩
  · by_contra hc
    exact hJImpl (funext fun _ => by simp [addMonoidAlgebraSingle_7, show J ≠ {0} from
      fun h => hc (by simp [h])])
  · have hJImpl : J = {0} := by
      by_contra hJImpl
      simp [addMonoidAlgebraSingle_7, hJImpl] at ha
    exact absurd (by fin_cases i; simp [hJImpl]) hi

end Arithmetic.AbelianHeights.UniformCechExactness
