import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

namespace Arithmetic.E.InlCondition.filterInProof.SubmoduleSubgroupEquivCondition_6
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E Arithmetic.E.InlCondition

theorem submoduleEIdentity : SubmoduleConditionCondition_31 := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hZInProof, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 g E hE => ?_⟩
  have hZImpl : submoduleInProof_21 g⁻¹ (submoduleInProof_21 g Z) = Z := funext fun α => ResidueGeometry.ILeSqrtOfSqLeTheory.eIdentity g (Z α)
  have hEImpl : ZModCondition ((P : ℕ) ^ n) Z (fun α => moveVar g⁻¹ (E α)) p := by
    have := hZInProof _ (submoduleInProof_21 g Z) E p hE (fun α => (hL α).locInProof g) g⁻¹
    rwa [hZImpl] at this
  have hEE : (fun α => moveVar g (moveVar g⁻¹ (E α))) = E := funext fun α => by
    simpa using ResidueGeometry.ILeSqrtOfSqLeTheory.eIdentity g⁻¹ (E α)
  have key := hw P hP (fun α => moveVar g⁻¹ (E α)) g hEImpl.1
  rw [hEE] at key
  have hred : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := ArithmeticGaussianGeometry.resIdentity_5 P g y
  rw [← key, hred, dist_smul]
  exact hT P hP logHeightInProof_8 _ hEImpl

theorem arithmeticInlCondition_6 : HeightTransferCondition_46 := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP logHeightInProof_8 E hE => h' P hP logHeightInProof_8 g E hE⟩

end Arithmetic.E.InlCondition.filterInProof.SubmoduleSubgroupEquivCondition_6
