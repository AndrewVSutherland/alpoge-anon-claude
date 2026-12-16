import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk
import P.CurvesOverFunctionFields.SlopeInequality.SumIdentity

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem submoduleSumMem_2 : ArithmeticCondition_118 := by
  intro k V V' _ _ _ _ _ U'
  refine ⟨fun I U s hs h => ?_, fun U => ?_⟩
  · obtain ⟨r, u, q, -, hq, -, q1Impl, rfl⟩ := arithmeticValuation_2 k V V' ⊤ U' s hs
    obtain ⟨g, -, hg⟩ := sumIdentity_232 hq
    refine Submodule.sum_mem _ fun l _ => boxMembership ((Submodule.mem_iInf _).2 fun p => ?_) (q1Impl l)
    have := submoduleISupInduction (p := fun s => TensorProduct.rid k V ((g l).lTensor V s) ∈ U p)
      (fun u hu q _ => by simpa using (U p).smul_mem _ hu) (fun s t h1 h2 => by simpa using add_mem h1 h2) (h p)
    simpa [hg] using this
  · have e := LinearEquiv.ofInjective (TensorProduct.mapIncl U U')
      (Module.Flat.tensorProduct_mapIncl_injective_of_right U U')
    rw [show LinearMap.range (TensorProduct.mapIncl U U') = box U U' from TensorProduct.range_mapIncl U U'] at e
    exact ⟨by rw [← e.finrank_eq, finrank_tensorProduct], fun _ _ => Module.Finite.equiv e⟩

end Arithmetic.FunctionFieldCurves.SlopeInequality
