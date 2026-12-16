import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

theorem hframeDep : DepConditionCondition_14 := by
  intro hptImpl mulLeAdd A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := hptImpl K.S P (matrixDep_4 K dep z) E hP (((mulLeAdd K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.finrankBound P).act.hom h).app Unit ((K.S.mvPolynomialEqAeval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.mvPolynomialEqAeval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
    rw [← GaussianGeometry.stepEqAct, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.finrankBound P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SubmoduleSystem.Hom.appIdentity_3, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.finrankBound P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SubmoduleSystem.Hom.appIdentity, ihx, ihy]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
