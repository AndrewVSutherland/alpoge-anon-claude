module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem closedLeRflLe (t : Matrix κ' κ O) (c : O) (N : ℕ) :
    subInProof_33 T ω t (subInProof_36 T ω c (T.o.pow (κ × D)) ⊔ T.scale N (T.o.pow (κ × D))) ≤
      subInProof_36 T ω c (T.o.pow (κ' × D)) ⊔ T.scale N (T.o.pow (κ' × D)) := by
  classical
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  have hClosedIdentity_3 : T.o.pow (κ' × D) ∈ T.C (κ' × D) := ClosedSubmoduleSystem.hSSIdentityMem
  have hmo : (T.o.pow (κ × D)).map (idealMemAdjoin ω t) ≤ T.o.pow (κ' × D) := SubalgebraIsFractionRingCondition.monoIdentityLe _ le_rfl
  simp only [subInProof_36, subInProof_33]
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
  refine sup_le_sup ?_ ?_
  · have e : idealMemAdjoin ω t * idealMemAdjoin ω (c • (1 : Matrix κ κ O)) = idealMemAdjoin ω (c • (1 : Matrix κ' κ' O)) * idealMemAdjoin ω t := by
      rw [← polynomialIdentity_5, ← polynomialIdentity_5, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [SubmoduleSystem.Sub.hIdentity, e, ← SubmoduleSystem.Sub.hIdentity]
    exact SubmoduleSystem.Sub.monoIdentity _ hmo
  · rw [← ClosedSubmoduleSystem.mapMatrixEqUnits _ _ hPrimrecSuccIdentity_3]
    exact (ClosedSubmoduleSystem.monotoneInProof _ (T.map_mem_C _ _ hPrimrecSuccIdentity_3) hClosedIdentity_3).2 hmo

theorem closedSBoundLe_2 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) (t : Matrix κ' κ O) :
    subInProof_33 T ω t (u κ) ≤ u κ' := by
  have hContDiffAtIdentity_4 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ClosedSubmoduleSystem.sBound (T.map_mem_C _ _ hContDiffAtIdentity_4) (hu κ').1 fun n => ?_
  simp only [ClosedSubmoduleSystem.subInProof]
  rw [(hu κ').2 n]
  calc subInProof_33 T ω t (u κ) ≤ subInProof_33 T ω t (u κ ⊔ T.scale n (T.o.pow (κ × D))) :=
        SubmoduleSystem.Sub.monoIdentity _ le_sup_left
    _ = subInProof_33 T ω t (subInProof_36 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.scale n (T.o.pow (κ × D))) := by
        rw [(hu κ).2 n]
    _ ≤ _ := closedLeRflLe T ω t (ε n) n

theorem appIdentity_53 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) {Γ : Type} [Group Γ]
    (a : T.Action Γ) (g : Γ) : a.app g (u κ) = u κ := by
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  have hContDiffAtIdentity_4 : u κ ∈ T.C (κ × D) := (hu κ).1
  have hAppEqMem_2 : a.app g (u κ) ∈ T.C (κ × D) := a.mem g _ hContDiffAtIdentity_4
  have hIcoInclusion : ∀ n : ℕ, T.subInProof n (a.app g (u κ)) = T.subInProof n (u κ) := by
    intro n
    have hPowLeJ_6 : T.scale n (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.scale_mem_C _ _ hPrimrecSuccIdentity_3
    have hsC : subInProof_36 T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_mem_C _ _ hPrimrecSuccIdentity_3
    simp only [ClosedSubmoduleSystem.subInProof]
    calc a.app g (u κ) ⊔ T.scale n (T.o.pow (κ × D)) = a.app g (u κ ⊔ T.scale n (T.o.pow (κ × D))) := by
          rw [a.sup g _ hContDiffAtIdentity_4 _ hPowLeJ_6, a.appIdentity_8]
      _ = a.app g (subInProof_36 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.scale n (T.o.pow (κ × D))) := by
          rw [(hu κ).2 n]
      _ = subInProof_36 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.scale n (T.o.pow (κ × D)) := by
          rw [a.sup g _ hsC _ hPowLeJ_6, a.appIdentity_8]
          congr 1
          simp only [subInProof_36, subInProof_33]
          rw [a.map g _ _ hPrimrecSuccIdentity_3, a.o g]
      _ = u κ ⊔ T.scale n (T.o.pow (κ × D)) := ((hu κ).2 n).symm
  exact le_antisymm (ClosedSubmoduleSystem.sBound hAppEqMem_2 hContDiffAtIdentity_4 fun n => (hIcoInclusion n).symm ▸ le_sup_left)
    (ClosedSubmoduleSystem.sBound hContDiffAtIdentity_4 hAppEqMem_2 fun n => (hIcoInclusion n) ▸ le_sup_left)

end ZeroFreeHalfPlane.Field
