import P.ResidueGeometry.WittLinearExtensions.LamGamCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem submoduleZModGt_12 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    IsUniformLocal (fun ω b => submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 b ω) := by
  have h := ResidueGeometry.IsUniformLocal.comp (matrixZModZModGt (ι := ι) (1 : stableGLModPow p o) 2)
    (ResidueGeometry.uniqueApplySymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submoduleZMod_20, Equiv.arrowCongr, ResidueGeometry.column] <;> rfl

theorem lamGam : LamSubfieldCondition_3 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have hupImpl : ((X.finsuppEqAdd 0).map hφ).up = S.G (gam U) (o + 1) (o + 1) (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) := by
    show isHomogeneousInProof hφ (X.finsuppEqAdd 0).up = _
    rw [X.algebraMapEqFinrank, zero_smul, add_zero]
    refine (hX _ (.inl (submoduleFgSpanSingleton _ _))).trans ?_
    rw [S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd ok.pf submoduleSubfield_7 le_rfl]
  rw [hupImpl]
  have hE : IsUniformLocal fun ω (_ : Unit) => isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) ω :=
    ResidueGeometry.IsUniformLocal.comp (lowDependsOn submoduleSubfield_7) (ResidueGeometry.uniqueApplySymmApply (Equiv.funUnique Unit _).symm)
  have hvar : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 β ω) =
      fun _ => isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) := by
    funext α ω
    simp [submoduleZMod_20]
  have hframe : OrthonormalCondition (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hpullImpl := hξ.2.pull (A := Unit) (σ := Unit)
    (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (submoduleZModGt_12 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hvar α) ω]; exact hE) hframe
  have mulLeAdd : (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixFinrank 0 := by
    ext _ b
    cases b <;> simp [matrixFinrank]
  have hbase : ξ (fun _ : Unit => isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) (Pi.single ((), Fin.last o) 1) =
      S.G (gam U) (o + 1) (o + 1) (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.finsuppIdentity_3 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → MixedSampleSpace → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) (Pi.single ((), Fin.last o) 1)) hvar.symm).trans (hpullImpl.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (WittVectorSubfieldCarrier p) =>
    ξ (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0) w (Pi.single ((), Fin.last o) 1)) mulLeAdd

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
