module
public import P.ResidueConePoints.ProfileLinks.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem measurableCondition_3 (n : ℕ) : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [Fact p.Prime] in
theorem subEqZero_14 (θ : ℝ≥0) : (fun i μ => (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

include S in
theorem valueEqZero_260 (θ : ℝ≥0) : ResidueGeometry.aevalEqRange W θ (0 : W.M.F) = 0 := by
  have h := spanRangeIdentity_22 S (measurableCondition_3 1) (measurableCondition_3 1) θ (j := 0)
  rw [subEqZero_14, valueEqZero_37 S (LevelLift.generalPositionSubmoduleZMod_2 0).valuationIdentity_2, valueEqZero_37 S (LevelLift.generalPositionSubmoduleZMod_2 1).valuationIdentity_2, boxEqTop] at h
  exact h

theorem spanRangeIdentity_16 {j : ℕ} (ha : MeasurableCondition (j + 1) a) (hc : MeasurableCondition (j + 1) c) (θ : ℝ≥0)
    {E E' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E E')) :
    ResidueGeometry.aevalEqRange W θ (spanRange S (j + 1) a E ⊞₂ spanRange S (j + 1) c E') =
      spanRange S (j + 1) (fun i μ => a i μ - θ) E ⊞₂ spanRange S (j + 1) (fun i μ => c i μ - θ) E' := by
  have mulVecMulVecMulVecSmulMem : LevelLift.GeneralPositionImpl (LevelLift.flatInProof p j 0 1) (LevelLift.submoduleZMod_9 p j 0 1) := LevelLift.generalPositionSubmoduleZMod (by norm_num)
  have u0 : IsUniformLocal (LevelLift.submoduleZMod_6 p j 0) := (LevelLift.generalPositionSubmoduleZMod_2 0).valuationIdentity_2
  have u1 : IsUniformLocal (LevelLift.submoduleZMod_6 p j 1) := (LevelLift.generalPositionSubmoduleZMod_2 1).valuationIdentity_2
  have hu : IsFixedByStabilizer (LevelLift.submoduleZMod_9 p j 0 1)
      (spanRange S (j + 1) a (LevelLift.submoduleZMod_6 p j 0) ⊞₂ spanRange S (j + 1) c (LevelLift.submoduleZMod_6 p j 1)) :=
    submoduleMatrixGt (((spanRange_4 S ha).eqv.aevalEqU u0).mono submoduleInjective) (((spanRange_4 S hc).eqv.aevalEqU u1).mono submoduleInjective_2)
  obtain ⟨g, hg, hg'⟩ := IsUniformLocal.residualByPowEqDecayLog mulVecMulVecMulVecSmulMem.valuationIdentity_2 hE
  subst hg hg'
  rw [← (spanRange_4 S ha).eqv g _ u0, ← (spanRange_4 S hc).eqv g _ u1, ← isometrySmulLipschitzWithEq, ← monoSubsetUnionRightEq g (hu.impMono mulVecMulVecMulVecSmulMem.valuationIdentity_2.1) θ,
    spanRangeIdentity_22 S ha hc θ, isometrySmulLipschitzWithEq, (spanRange_4 S (measurableConditionGtSub ha θ)).eqv g _ u0,
    (spanRange_4 S (measurableConditionGtSub hc θ)).eqv g _ u1]

theorem spanRangeEqZero_2 (a : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ 0)) : spanRange S 0 a E = 0 := by
  simp [spanRange, boxSum]

end ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory
