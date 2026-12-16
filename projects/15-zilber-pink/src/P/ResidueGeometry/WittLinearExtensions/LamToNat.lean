import P.ResidueGeometry.WittLinearExtensions.LamGamCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p o : ℕ}

private theorem submoduleZModGt_6 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    IsUniformLocal (fun ω b => submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 b ω) := by
  have h := (matrixZModZModGt (ι := ι) (1 : stableGLModPow p o) 2).comp
    (ResidueGeometry.uniqueApplySymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submoduleZMod_20, ResidueGeometry.column, Equiv.arrowCongr, finTwoEquiv]

private theorem updateEqSubmoduleZMod (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => isHomogeneousIdentity ι (basisVec k.toNat : VectorModPow p o)) false
      (isHomogeneousIdentity ι (∑ k : Bool, (if k then z else 1) • basisVec k.toNat : VectorModPow p o)) =
      submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, isHomogeneousIdentity, ResidueGeometry.formEqSym, ResidueGeometry.mulEqMvPolynomial]
  cases b <;> simp [submoduleZMod_20, add_comm]

private theorem submoduleSubfieldEqAevalIdentity (z : ZMod (p ^ (o + 1))) :
    isHomogeneousMemAlgebraMap (basisVec 0 + z • basisVec 1 : VectorModPow p o) (o + 1) = aevalIdentity_2 (∑ k : Bool, (if k then z else 1) • basisVec k.toNat : VectorModPow p o) := by
  simp [isHomogeneousMemAlgebraMap, aevalIdentity_2, add_comm]

theorem lamToNat : LamSubfieldCondition_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨submoduleZModGt_6 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, totalDegreeIffEval⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.finsuppEqAdd z).map hφ := by
    refine MatrixZModCondition.ext ?_ ?_
    · rw [up]
      change _ = isHomogeneousInProof hφ (X.finsuppEqAdd z).up
      rw [SubfieldActSubgroupZModModulesData.algebraMapEqFinrank, isHomogeneousInProof, val _ (.inl (submoduleFgSpanSingleton _ _)), submoduleSubfieldEqAevalIdentity]
      rfl
    · rw [totalDegreeIffEval]
      change _ = isHomogeneousInProof hφ (X.finsuppEqAdd z).totalDegreeIffEval
      rw [SubfieldActSubgroupZModModulesData.stabEq_2, isHomogeneousInProof, val _ (.inr (filterUpwardsEventuallyNeAtTop _ _))]
      rfl
  rw [← hNX, ← updateEqSubmoduleZMod ι z]
  exact hN

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
