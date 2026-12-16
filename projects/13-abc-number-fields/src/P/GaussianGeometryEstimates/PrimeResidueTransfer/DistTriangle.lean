import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace Arithmetic.E.InlCondition.filterInProof.DistLeMulMassTheory
open ArithmeticProofFramework Arithmetic.E Arithmetic.E.InlCondition

theorem submoduleCondition_8 : SubmoduleCondition_23 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHeightInProof_8 E hE => (h P hP logHeightInProof_8 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem liftRes : SubmoduleCondition_37 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  rw [ArithmeticProofFramework.ResidueGeometry.Lift.resIdentity_6]
  exact (L2Filtration.distBound_2 (show ArithmeticProofFramework.totalRank ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
      (h P hP logHeightInProof_8 E hE)

theorem subAddCancel (hV : SubmoduleConditionZSubmodule) : SubmoduleCondition_33 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, zModAddBound, _, _, _, _, _, unfoldLeTrans_2,
      _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => h P hP logHeightInProof_8 E ?_⟩
  have := zModAddBound _ Z' Z E (p - π) π hE (unfoldLeTrans_2 Z Z' π hoff)
  rwa [sub_add_cancel] at this

theorem distDistLeMul : SubmoduleDistCondition_2 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  have h1 : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
    simpa using (ArithmeticGaussianGeometry.distBound_3 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) (w P E), h P hP logHeightInProof_8 E hE]

theorem distTriangle : SubmoduleDistCondition_3 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  linarith [dist_triangle (A.reduceFiltration P y) (w P E) (w' P E), h P hP logHeightInProof_8 E hE, hw P hP E hE.1]

theorem liftResDistTriangle_2 : SubmoduleConditionCondition_17 := fun _ _ => submoduleCondition_8
theorem liftResDistTriangle : SubmoduleConditionCondition_20 := fun _ _ => liftRes
theorem distTriangle_2 : HeightTransferCondition_44 := fun hV _ => subAddCancel hV
theorem distTriangle_4 : HeightTransferCondition_37 := fun _ _ => distDistLeMul
theorem distTriangle_3 : HeightTransferCondition_40 := fun _ _ => distTriangle

end Arithmetic.E.InlCondition.filterInProof.DistLeMulMassTheory
