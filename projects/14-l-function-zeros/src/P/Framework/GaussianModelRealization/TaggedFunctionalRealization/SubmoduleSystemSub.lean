module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.MonoLevel
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.IsomRelIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem SubMonoMonotoneShiftData.submoduleSystemSub_9 {τ : PreorderMonotoneMonotoneShiftData T} (R : τ.SubMonoMonotoneShiftData) : Nonempty τ.LamSubMonoShiftData := by
  have hO (φ : ℝ) : R.isomRelIdentity.finRelDistinct.subInProof_45 φ Unit = R.idealMvPowerSeries φ := by rw [R.negNegEq, SubmoduleSystem.Sub.nIdentity]
  have hatom : (fun p : T × ℝ => R.U p.1 ⊔ R.isomRelIdentity.finRelDistinct.subInProof_45 p.2 Unit) = R.isomRelIdentity.U :=
    funext fun p => by rw [hO]; rfl
  have hgen : R.isomRelIdentity.finRelDistinct.GeneralPositionImpl fun p : T × ℝ => R.U p.1 ⊔ R.isomRelIdentity.finRelDistinct.subInProof_45 p.2 Unit :=
    (congrArg (R.isomRelIdentity.finRelDistinct.GeneralPositionImpl (A := T × ℝ)) hatom).mpr R.isomRelIdentity.gen
  exact ⟨{
    N := R.isomRelIdentity.finRelDistinct
    powDvdIdeal := R.powDvdIdeal
    U := R.U
    mono := R.mono
    unitInProof := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.isomRelIdentity.finRelDistinct.L Unit) = ⟨_, R.isomRelIdentity.gen.1 (l, φ)⟩ :=
        Subtype.ext (congrFun hatom (l, φ))
      rw [e, hO]
      exact (R.isomRelIdentity.shiftIdentity_12 ϑ (l, φ) _).trans (R.subIdentity_85 ϑ (l, φ))
    value := fun φ ρ κ _ _ v l => by rw [R.negNegEq]; exact R.integralIdentityEqCard φ v l }⟩

theorem submoduleSystemSub_9 : Nonempty τ.LamSubMonoShiftData :=
  τ.monoLevel.elim fun R => R.submoduleSystemSub_9
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
