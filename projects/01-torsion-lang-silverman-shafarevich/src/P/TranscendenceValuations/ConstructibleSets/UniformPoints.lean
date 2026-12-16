import P.TranscendenceValuations.EffectiveIdealMembership.UniformCmpCondition
import P.TranscendenceValuations.ConstructibleSets.EvalEqFderiv
set_option autoImplicit false

theorem UniformPoints.CoeffSuccCCurryUncurryTheory.uniformPoints_87 (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) : UniformPoints.UniformUniformBoundsCondition_2 := fun cmp aevalIdentity μ twoInProof => by
  obtain ⟨G, cG, h⟩ := UniformPoints.SubsetAdjoinRangeSubsetIffTheory.valEqSum matrixInProof_23 cmp aevalIdentity twoInProof
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X mvPolynomialBound_4 => ?_⟩
  obtain ⟨𝒵, z1Impl, z2Impl, powMemAddSubmonoid⟩ := h k σ N l t ht K hK X mvPolynomialBound_4
  exact ⟨𝒵, z1Impl, z2Impl, fun Z m => ⟨(powMemAddSubmonoid Z m).1, (powMemAddSubmonoid Z m).2.imp fun _ q => ⟨q.2.1, q.1, q.2.2⟩⟩⟩
