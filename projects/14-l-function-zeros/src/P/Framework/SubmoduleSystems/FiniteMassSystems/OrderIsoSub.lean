module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubOrderIso

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub MapRelIffMapInfTheory
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {A B : M.toSubmoduleSystem.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def aevalEqZero_3 (T : (M.sNeMass A B h hfin).Sub ι) : M.toSubmoduleSystem.Sub ι := (up ι).symm (CompleteMeasuredSubmoduleSystem.lift T)

def subInProof_8 (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] :
    M.toSubmoduleSystem.Sub ι →o (M.sNeMass A B h hfin).Sub ι where
  toFun S := CompleteMeasuredSubmoduleSystem.finrankBound h hfin (up ι S)
  monotone' _ _ l := CompleteMeasuredSubmoduleSystem.finrankBoundBound_3 ((up ι).monotone l)

theorem liftIdentity_13 (T : (M.sNeMass A B h hfin).Sub ι) : up ι (aevalEqZero_3 T) = CompleteMeasuredSubmoduleSystem.lift T :=
  (up ι).apply_symm_apply _

theorem injectiveSub :
    Function.Injective (aevalEqZero_3 : (M.sNeMass A B h hfin).Sub ι → M.toSubmoduleSystem.Sub ι) :=
  (up ι).symm.injective.comp CompleteMeasuredSubmoduleSystem.injectiveGtCommute

theorem aboveIdentity_2 (S T : (M.sNeMass A B h hfin).Sub ι) : aevalEqZero_3 (S ⊓ T) = aevalEqZero_3 S ⊓ aevalEqZero_3 T := by
  rw [aevalEqZero_3, CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank, OrderIso.map_inf]; rfl

theorem aboveIdentity (S T : (M.sNeMass A B h hfin).Sub ι) : aevalEqZero_3 (S ⊔ T) = aevalEqZero_3 S ⊔ aevalEqZero_3 T := by
  rw [aevalEqZero_3, CompleteMeasuredSubmoduleSystem.liftIdentity_3, OrderIso.map_sup]; rfl

theorem subEqCastSucc : aevalEqZero_3 (⊤ : (M.sNeMass A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CompleteMeasuredSubmoduleSystem.liftEqCastSucc, powLeAdd_3])

theorem aboveEqLow : aevalEqZero_3 (⊥ : (M.sNeMass A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CompleteMeasuredSubmoduleSystem.liftEqSucc, powLeAdd_3])

theorem subIdentity_7 (t : Matrix κ ι ℚ) (S : (M.sNeMass A B h hfin).Sub ι) :
    aevalEqZero_3 (S.map t : (M.sNeMass A B h hfin).Sub κ) = (aevalEqZero_3 S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 (by rw [CompleteMeasuredSubmoduleSystem.liftIdentity, OrderIso.map_sup, mapMatrixIdentity_4, liftIdentity_13, powLeAdd_3])

theorem comapIdentity_8 (t : Matrix κ ι ℚ) (S : (M.sNeMass A B h hfin).Sub κ) :
    aevalEqZero_3 (S.comap t : (M.sNeMass A B h hfin).Sub ι) = (aevalEqZero_3 S).comap t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CompleteMeasuredSubmoduleSystem.liftIdentity_6, OrderIso.map_inf, comapSubmoduleIdentity_17, liftIdentity_13, powLeAdd_3])

theorem leIffLeLiftIdentityLe_2 (T : (M.sNeMass A B h hfin).Sub ι) : B.pow ι ≤ aevalEqZero_3 T :=
  aboveEqLow (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (CompleteMeasuredSubmoduleSystem.liftIff.2 bot_le)

theorem leIffLeLiftIdentityLe (T : (M.sNeMass A B h hfin).Sub ι) : aevalEqZero_3 T ≤ A.pow ι :=
  subEqCastSucc (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (CompleteMeasuredSubmoduleSystem.liftIff.2 le_top)

theorem relIdentity_39 (S T : (M.sNeMass A B h hfin).Sub ι) :
    (M.sNeMass A B h hfin).rel S T = M.rel (aevalEqZero_3 S) (aevalEqZero_3 T) := by
  rw [CompleteMeasuredSubmoduleSystem.relIdentity_23, ← liftIdentity_13 S, ← liftIdentity_13 T, relIdentity_16]

theorem sIdentity_27 {S : M.toSubmoduleSystem.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) :
    aevalEqZero_3 (subInProof_8 h hfin ι S) = S := by
  refine (up ι).symm_apply_eq.2 ?_
  change CompleteMeasuredSubmoduleSystem.lift (CompleteMeasuredSubmoduleSystem.finrankBound h hfin (up ι S)) = _
  rw [CompleteMeasuredSubmoduleSystem.liftIdentity_4, ← powLeAdd_3, ← powLeAdd_3, inf_eq_left.2 ((up ι).monotone h₂),
    sup_eq_left.2 ((up ι).monotone h₁)]

theorem tIdentity_11 (T : (M.sNeMass A B h hfin).Sub ι) : subInProof_8 h hfin ι (aevalEqZero_3 T) = T :=
  injectiveSub (sIdentity_27 (leIffLeLiftIdentityLe_2 T) (leIffLeLiftIdentityLe T))

theorem tIdentity_8 {S : M.toSubmoduleSystem.Sub ι} {T : (M.sNeMass A B h hfin).Sub ι} (e : aevalEqZero_3 T = S) :
    subInProof_8 h hfin ι S = T :=
  e ▸ tIdentity_11 T

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
