module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubmoduleSystemRel

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

open Classical in
structure ClosedBasisSubIsoData (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O) (f : ℕ) where
  Q : CompleteMeasuredSubmoduleSystem.{0} ℤ
  isoInProof : MeasuredSubmoduleSystem.{0} O
  J : ∀ (κ : Type) [Fintype κ], Q.toSubmoduleSystem.Sub κ ↪o T.Sub (κ × D)
  iso : ∀ (κ : Type) [Fintype κ], isoInProof.toSubmoduleSystem.Sub κ ≃o Q.toSubmoduleSystem.Sub κ
  subInProof_94 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ SubCondition_2 T ω S
  hRelIdentity_3 : ∀ {κ : Type} [Fintype κ] (A B : Q.toSubmoduleSystem.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * Q.rel A B
  hRelIdentity_4 : ∀ {κ : Type} [Fintype κ] (A B : isoInProof.toSubmoduleSystem.Sub κ), Q.rel (iso κ A) (iso κ B) = isoInProof.rel A B
  castInProof_5 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : Q.toSubmoduleSystem.Sub κ),
    J κ' (A.map t) = subInProof_33 T ω (toidealMvPowerSeries t) (J κ A)
  matrixSub_13 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : Q.toSubmoduleSystem.Sub κ'),
    J κ (B.comap t) = subInProof_70 T ω (toidealMvPowerSeries t) (J κ' B)
  subInProof_139 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Q.toSubmoduleSystem.Sub κ) (B : Q.toSubmoduleSystem.Sub κ'),
    J (κ ⊕ κ') (A.directSum B) = ((J κ A).directSum (J κ' B)).map (matrixInProof_337 (Equiv.sumProdDistrib κ κ' D).symm)
  matrixSub_4 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : isoInProof.toSubmoduleSystem.Sub κ),
    J κ' (iso κ' (A.map t)) = subInProof_33 T ω t (J κ (iso κ A))
  matrixSub_10 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (B : isoInProof.toSubmoduleSystem.Sub κ'),
    J κ (iso κ (B.comap t)) = subInProof_70 T ω t (J κ' (iso κ' B))
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : isoInProof.toSubmoduleSystem.Sub κ),
    iso κ' (A.map (toidealMvPowerSeries t)) = (iso κ A).map t
  matrixSub_5 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : isoInProof.toSubmoduleSystem.Sub κ'),
    iso κ (B.comap (toidealMvPowerSeries t)) = (iso κ' B).comap t
  subInProof_101 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : isoInProof.toSubmoduleSystem.Sub κ) (B : isoInProof.toSubmoduleSystem.Sub κ'),
    iso (κ ⊕ κ') (A.directSum B) = (iso κ A).directSum (iso κ' B)

theorem spanIdentity_40 (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O) (f : ℕ) (hf : 0 < f) :
    Nonempty (ClosedBasisSubIsoData T ω f) := by
  classical
  exact ⟨{
    Q := relStrict ω T f hf
    isoInProof := submoduleSystemRel_4 ω T f
    J := fun κ _ => OrderEmbedding.ofMapLEIff (subInProof_114 ω T κ) (fun _ _ => iffSubmoduleMapLeMapIffOfInjective ω T)
    iso := fun κ _ => submoduleSystemSub_27 ω T κ
    subInProof_94 := fun S => by
      convert rangeIff_12 ω T S using 1
      exact ⟨fun ⟨A, h⟩ => ⟨A, h⟩, fun ⟨A, h⟩ => ⟨A, h⟩⟩
    hRelIdentity_3 := fun A B => relIdentity_70 ω T hf A B
    hRelIdentity_4 := fun _ _ => rfl
    castInProof_5 := fun t A => subtypeEqInProof_2 ω T t A
    matrixSub_13 := fun t B => comapSubmoduleIdentity_48 ω T t B
    subInProof_139 := fun A B => directSumSubmodulesIdentity_17 ω T A B
    matrixSub_4 := fun t A => subtypeEqInProof_5 ω T t A
    matrixSub_10 := fun t B => comapSubmoduleIdentity_66 ω T t B
    iso_map := fun t A => subtypeEqInProof_6 ω T t A
    matrixSub_5 := fun t B => comapSubmoduleIdentity_65 ω T t B
    subInProof_101 := fun A B => directSumSubmodulesIdentity_20 ω T A B }⟩

end ZeroFreeHalfPlane.Field
