import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesSupportMonomialCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem appIdentity_41 {T : ClosedSubmoduleSystem} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.limUnderAtTop_2 (a.app g S) (a.app g n) = T.limUnderAtTop_2 S n := by
  unfold ClosedSubmoduleSystem.limUnderAtTop_2
  congr 1
  funext φ
  have hX : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.scale_mem_C _ _ hS)
  simp only [SubmoduleSystem.Sub.nIdentity]
  rw [← a.scale g _ S hS, ← a.degreeOfLeN g hn (T.scale_mem_C _ _ hS)]
  unfold ClosedSubmoduleSystem.comapDistinct
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem unfoldAppIdentityEq (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (g : subgroupEquiv) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.grpOverPrimes q (A.cardPos_2 g T) (g • n) = A.B.grpOverPrimes q T n := by
  unfold NumberFieldPrimesPlaceDegData.grpOverPrimes
  rw [← A.B.hAppEqGrpOver q g Unit T]
  exact appIdentity_41 (A.B.aevalEqValuationSubring q) g (A.B.hGrpOverIdentity q T).1.1 ((A.natDegreeNeEval_2 q).T.L_le_C _ n.pt.2)

theorem polynomialLog : PrimesSubgroupEquivCondition_3 := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [SubmoduleMaskElimMaskData.polynomialInProof_2, SubmoduleMaskElimMaskData.polynomialInProof_2, A.cardPosIdentity g hT, unfoldAppIdentityEq]
  · rw [SubmoduleMaskElimMaskData.logInProof_2, SubmoduleMaskElimMaskData.logInProof_2]
    change A.D (A.toMassActSubmoduleSystemChainData.actFiltration g y) - Real.log q * (A.natDegreeNeEval_2 q).b (A.toMassActSubmoduleSystemChainData.actFiltration g y) (g • n) = _
    rw [A.actNatAbsEq g hy, (A.placeEq q g y y n).2]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
