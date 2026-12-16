import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

open Module FunctionFieldCurves Polynomial
open scoped Classical

namespace FinsumMemEqFiniteToFinsetSumHliftTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def toFunFinrankBound [IrreducibleSubmoduleCondition k K] (hL : FramePlaceCondition_3) (X : Frame k K) (y : PlaceImpl k K) : K →ₗ[k] k where
  toFun := X.finrankBound y
  map_add' f g := (hL k K X y f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, RingHom.id_apply, smul_eq_mul]
    exact (hL k K X y f 1 c).2

theorem submoduleEqToFinset (X : Frame k K) (c : k) (η : K)
    (hfin : {y : PlaceImpl k K | y.oneLeFinrank 1 (X.x - algebraMap k K c)}.Finite) :
    submoduleInProof_2 X c η = ∑ y ∈ hfin.toFinset, X.finrankBound y η :=
  finsum_mem_eq_finite_toFinset_sum (fun y => X.finrankBound y η) hfin

end FinsumMemEqFiniteToFinsetSumHliftTheory

open FinsumMemEqFiniteToFinsetSumHliftTheory in
theorem hTToFinset : ValuationConditionBelowCondition_2 := by
  intro hC hP hO hT hK k K _ _ _ _ X s b hB
  obtain ⟨-, -, -, hfin, -⟩ := hO k K X s b hB
  have hT' := hT k K X s b hB
  refine ⟨fun u => ?_, fun d a ha η hη => ?_⟩
  · refine ⟨∑ i, u i • ∑ y ∈ (hfin (b i)).toFinset, toFunFinrankBound hC.ratFunc_13 X y, fun η hη => ?_⟩
    rw [(hT' η hη).2.2.2 u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [submoduleEqToFinset X (b i) η (hfin (b i))]
    rfl
  · obtain ⟨hlift, θ, hθ, -⟩ := hP k K X
    obtain ⟨a', ⟨ha', hHaHlift⟩, -⟩ := hlift d 0
    have e1 : flipCondition X a η = flipCondition X a' η :=
      (hθ d a ha ⟨η, hη⟩).trans (hθ d a' ha' ⟨η, hη⟩).symm
    rw [e1, hK k K X s b hB d a' ha' hHaHlift η hη, (hT' η hη).2.2.2 (fun i => d (b i))]

end Arithmetic.Parshin.Val
