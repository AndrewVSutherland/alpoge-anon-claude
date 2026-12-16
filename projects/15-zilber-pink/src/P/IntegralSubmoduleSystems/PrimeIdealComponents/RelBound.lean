module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubFib
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework

variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι]

theorem relBound_71 {R B B' : T.Sub ι} (hR : R ∈ T.C ι) (hB : B ∈ T.C ι) (hB' : B' ∈ T.C ι)
    (htargetInProof : B ≤ B') (hfin : T.rel (R ⊓ B') B ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    T.rel (R ⊓ B') (T.scale s B') ≤ T.rel (R ⊓ B) (T.scale s B) := by
  have hAlgebraMapMemO : R ⊓ B ∈ T.C ι := (T.C ι).inf_mem hR hB
  have hInfMemIdentity : R ⊓ B' ∈ T.C ι := (T.C ι).inf_mem hR hB'
  have logHeightInProof_8 : T.scale s B ≤ B := T.scale_le s hs B hB
  have hMemInsertOfMemIdentity : T.scale s B' ≤ B' := T.scale_le s hs B' hB'
  have logHeightInProof_11 : T.scale s B ≤ T.scale s B' := (ClosedSubmoduleSystem.monotoneInProof s hB hB').2 htargetInProof
  have hCardLeR : R ≤ T.scale (-s) R := by
    have h := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (S := R) (show -s ≤ 0 by linarith) hR
    rwa [ClosedSubmoduleSystem.sIdentity hR] at h
  have hR' : T.scale s (T.scale (-s) R) = R := by
    rw [← ClosedSubmoduleSystem.singleEqMul s (-s) hR, add_neg_cancel, ClosedSubmoduleSystem.sIdentity hR]
  have mulBoundInProof_3 : R ⊓ T.scale s B' = T.scale s (T.scale (-s) R ⊓ B') := by
    rw [ClosedSubmoduleSystem.infMemHSEq s (T.scale_mem_C _ R hR) hB', hR']
  have k1Impl : T.rel (R ⊓ B') (R ⊓ B) = T.rel (R ⊓ B') B := by
    rw [← T.rel_inf (R ⊓ B') B, inf_assoc, inf_eq_right.2 htargetInProof]
  have k2Impl : T.rel (R ⊓ B) (R ⊓ T.scale s B) = T.rel (R ⊓ B) (T.scale s B) := by
    rw [← T.rel_inf (R ⊓ B) (T.scale s B), inf_assoc, inf_eq_right.2 logHeightInProof_8]
  have k3 : T.rel (R ⊓ B') (R ⊓ T.scale s B') = T.rel (R ⊓ B') (T.scale s B') := by
    rw [← T.rel_inf (R ⊓ B') (T.scale s B'), inf_assoc, inf_eq_right.2 hMemInsertOfMemIdentity]
  have k4 : T.rel (R ⊓ T.scale s B') (R ⊓ T.scale s B) = T.rel (R ⊓ T.scale s B') (T.scale s B) := by
    rw [← T.rel_inf (R ⊓ T.scale s B') (T.scale s B), inf_assoc, inf_eq_right.2 logHeightInProof_11]
  have k5 : T.rel (R ⊓ B') B ≤ T.rel (R ⊓ T.scale s B') (T.scale s B) := by
    rw [mulBoundInProof_3, ClosedSubmoduleSystem.relEqENNReal s ((T.C ι).inf_mem (T.scale_mem_C _ R hR) hB') hB]
    exact ArithmeticProofFramework.RelAddEdistTheory.relBound_3 _ (inf_le_inf_right B' hCardLeR) B
  have h1 := T.rel_add (A := R ⊓ B') (B := R ⊓ B) (C := R ⊓ T.scale s B)
    (inf_le_inf_left R logHeightInProof_8) (inf_le_inf_left R htargetInProof)
  have h2 := T.rel_add (A := R ⊓ B') (B := R ⊓ T.scale s B') (C := R ⊓ T.scale s B)
    (inf_le_inf_left R logHeightInProof_11) (inf_le_inf_left R hMemInsertOfMemIdentity)
  rw [k1Impl, k2Impl] at h1
  rw [k3, k4] at h2
  have key : T.rel (R ⊓ B') B + T.rel (R ⊓ B') (T.scale s B') ≤
      T.rel (R ⊓ B') B + T.rel (R ⊓ B) (T.scale s B) := by
    rw [← h1, h2, add_comm]
    gcongr
  exact ENNReal.le_of_add_le_add_left hfin key

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
