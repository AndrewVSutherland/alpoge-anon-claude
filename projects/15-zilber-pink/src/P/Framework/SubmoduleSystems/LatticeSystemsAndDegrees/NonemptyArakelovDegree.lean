module

public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.FinsuppLinearCombinationsInCompletion

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ArithmeticGaussianGeometry WordSumSumSumCommTheory

theorem nonempty_arakelovDegree (A : ArithmeticGaussianGeometry) : Nonempty (ArakelovDegree A) := by
  classical
  obtain ⟨f, hf, φ, hφ, hr⟩ := aevalIdentity_30 A
  refine ⟨{
    deg := fun S => if h : A.IsStepGenerated S then f (idealInclusion S h) else 0
    summable := fun t _ => summableFinrankNe t
    nonpos := fun S h => by
      have := hr _ _ (.neg (idealInclusion S h)); rw [map_neg, hφ] at this; simp only [dif_pos h]; linarith
    directSum := fun S S' h h' => by
      have := hr _ _ (.add (idealInclusion S h) (idealInclusion S' h'))
      have := hr _ _ (.sub (idealInclusion S h) (idealInclusion S' h'))
      simp only [map_sub, map_add, hφ] at *
      simp only [dif_pos h, dif_pos h', dif_pos (submoduleSystemDirectSumSubmodules h h'), idealInclusionIdentity_13 h h']; linarith
    reindex := fun e S h => by simp only [dif_pos h, dif_pos (subInProof_16 _ h), idealInclusionIdentity_11 e h]
    act := @fun g _ _ S h => by simp only [dif_pos h, dif_pos (actApp g h), ← idealInclusionIdentity_10 g h, hf]
    step := fun U hU => by simpa only [dif_pos (submoduleSystemGen hU), hφ] using hr _ _ (.step hU)
    rationalImage := fun g S h hg => by
      have := hr _ _ (.evalDistinct hg h); rw [map_sub, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (subInProof_16 _ h)]; linarith
    cut := fun S h => by
      have := hr _ _ (.cut h); rw [map_sub, map_add, hφ, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (comapSubmoduleSub _ h), dif_pos (subInProof_16 _ h)]; linarith }⟩

end ArithmeticProofFramework
