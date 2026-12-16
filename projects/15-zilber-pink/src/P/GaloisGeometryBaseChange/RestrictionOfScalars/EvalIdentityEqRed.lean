module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubRange
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace LeISupOfLeISupLeTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem scalarColumnImageLeAdd (V : M.Sub Unit) (v : Unit → K) : V.columnImage v ≤ V := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := SubmoduleSystem.Sub.scalarColumnImageIff.1 hx
  have h : (fun i : Unit => v i • w) = v () • fun _ : Unit => w := by
    funext i
    cases i
    rfl
  rw [h]
  exact V.1.smul_mem _ hw

theorem vLeScalarColumnImage (V : M.Sub Unit) {v : Unit → K} (hvImpl : v () ≠ 0) : V ≤ V.columnImage v := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  refine SubmoduleSystem.Sub.scalarColumnImageIff.2 ⟨(v ())⁻¹ • x (), ?_, ?_⟩
  · have h : (fun _ : Unit => (v ())⁻¹ • x ()) = (v ())⁻¹ • x := by
      funext i
      cases i
      rfl
    rw [h]
    exact V.1.smul_mem _ hx
  · funext i
    cases i
    rw [smul_smul, mul_inv_cancel₀ hvImpl, one_smul]

end LeISupOfLeISupLeTheory

theorem valueNeZero_264 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
    (ω : Module.Basis D ℤ (𝓞 L)) {K : Type} [Field K] (f : 𝓞 L →+* K) : ∃ j, f (ω j) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : f 1 = 0 := by
    rw [← ω.sum_repr 1, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h j, smul_zero]
  have h2 := map_one f
  rw [h1] at h2
  exact zero_ne_one h2

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P)

theorem evalIdentityEqRed (U : A.M.Sub Unit) : evalIdentity_4.resSub ω ι (evalIdentity_4.ext Unit U) = A.red P U := by
  unfold NumberFieldBasisFinrankActData.resSub
  rw [evalIdentity_4.zEqW, ArithmeticGaussianGeometry.redEqSubmoduleSystem, FiniteMassSubmoduleSystem.subIdentity_61]
  obtain ⟨j, hj⟩ := valueNeZero_264 ω ι
  apply le_antisymm
  · exact iSup_le fun d => LeISupOfLeISupLeTheory.scalarColumnImageLeAdd _ _
  · refine (LeISupOfLeISupLeTheory.vLeScalarColumnImage _ (v := fun k => matrixInProof_108 ω ι Unit k ((), j)) ?_).trans (le_iSup_of_le j le_rfl)
    simpa [matrixInProof_108] using hj

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
