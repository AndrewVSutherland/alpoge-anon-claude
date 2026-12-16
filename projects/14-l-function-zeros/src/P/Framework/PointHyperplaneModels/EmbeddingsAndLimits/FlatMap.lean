module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def matrixInProof_307 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def submoduleInProof_469 : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem submoduleIff_50 {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ submoduleInProof_469 A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem arithmeticActionMatrix_3 (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => arithmeticAction W (matrixInProof_307 κ t) x (j, k)) = arithmeticAction (κ → W) t fun i k => x (i, k) := by
  funext j k
  classical
  simp [arithmeticActionEqSum, matrixInProof_307, Finset.sum_apply, Fintype.sum_prod_type, ite_smul]

theorem submoduleIdentity_145 (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    submoduleInProof_469 (B.comap (arithmeticAction (κ → W) t)) = (submoduleInProof_469 B).comap (arithmeticAction W (matrixInProof_307 κ t)) := by
  ext x
  simp only [submoduleIff_50, Submodule.mem_comap, arithmeticActionMatrix_3]

theorem submoduleIdentity_170 (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    submoduleInProof_469 (A.map (arithmeticAction (κ → W) t)) = (submoduleInProof_469 A).map (arithmeticAction W (matrixInProof_307 κ t)) := by
  ext x
  simp only [submoduleIff_50, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨fun p => y p.1 p.2, hy, funext fun (j, k) =>
      congrFun (congrFun ((arithmeticActionMatrix_3 t fun p => y p.1 p.2).trans hyx) j) k⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (arithmeticActionMatrix_3 t z).symm⟩
end Module

namespace SubmoduleSystem
variable (M : SubmoduleSystem.{u} R) (κ : Type) [Fintype κ]

theorem submoduleGt_54 : SubmoduleBotMemInfMemBotMemData R (κ → M.W) fun ι => {A | submoduleInProof_469 A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by simpa using M.bot_mem _
  inf_mem hA hB := by simpa using M.inf_mem hA hB
  sup_mem hA hB := by simpa using M.sup_mem hA hB
  map_mem t _ hA := by simpa [submoduleIdentity_170] using M.map_mem _ hA
  aMemComap t _ hB := by simpa [submoduleIdentity_145] using M.comap_mem _ hB

def existsSubalgebraAlgebraicIndependent : SubmoduleSystem.{u} R := subringLinearMap (κ → M.W) (fun ι => {A | submoduleInProof_469 A ∈ M.D (ι × κ)}) (submoduleGt_54 M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨submoduleInProof_469 (W := M.W) A.1, A.2⟩
  invFun B := ⟨(submoduleInProof_469 (W := M.W)).symm B.1, 
    (congrArg (· ∈ M.D _) (submoduleInProof_469.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext (submoduleInProof_469.symm_apply_apply A.1)
  right_inv B := Subtype.ext (submoduleInProof_469.apply_symm_apply B.1)
  map_rel_iff' := submoduleInProof_469.le_iff_le

theorem flatIffElim {A : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι} {x : ι × κ → M.W} :
    x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 := Iff.rfl

theorem flatIff {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  simpa using (flatIffElim (A := flat.symm B) (x := fun p : ι × κ => x p.1 p.2)).symm

theorem flat_map (t : Matrix ι' ι R) (A : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι) :
    flat (A.map t) = (flat A).map (matrixInProof_307 κ t) :=
  Subtype.ext (submoduleIdentity_170 t A.1)

theorem flatIdentity_2 (t : Matrix ι' ι R) (B : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι') :
    flat (B.comap t) = (flat B).comap (matrixInProof_307 κ t) :=
  Subtype.ext (submoduleIdentity_145 t B.1)

def subInProof_116 (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι :=
  flat.symm (Sub.pi fun _ : κ => A)

theorem flatEqSub (A : M.Sub ι) : flat (subInProof_116 κ A) = Sub.pi fun _ : κ => A :=
  flat.apply_symm_apply _

theorem iffFlatIffSub {A : M.Sub ι} {x : ι → κ → M.W} :
    x ∈ (subInProof_116 κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 := by
  rw [subInProof_116, flatIff, Sub.submoduleSystemIff]

omit [Fintype κ] [Fintype ι'] in
theorem arithmeticActionIdentity_107 (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => arithmeticAction (κ → M.W) t x j k) = arithmeticAction M.W t fun i => x i k := by
  funext j
  simp only [arithmeticActionEqSum, Finset.sum_apply, Pi.smul_apply]

theorem comapSubmoduleIdentity_64 (t : Matrix ι' ι R) (B : M.Sub ι') :
    subInProof_116 κ (B.comap t) = (subInProof_116 κ B).comap t := by
  ext x
  exact iffFlatIffSub.trans ((Sub.submoduleSystemIffArithmeticAction.trans iffFlatIffSub).trans (forall_congr' fun k =>
    (congrArg (· ∈ B.1) (arithmeticActionIdentity_107 t x k)).to_iff.trans Sub.submoduleSystemIffArithmeticAction.symm)).symm

theorem subEq_4 (t : Matrix ι' ι R) (A : M.Sub ι) :
    subInProof_116 κ (A.map t) = (subInProof_116 κ A).map t := by
  refine Sub.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · choose y hy hyx using fun k => Sub.specIffTop.mp (iffFlatIffSub.mp h k)
    refine Sub.specIffTop.mpr ⟨fun i k => y k i, iffFlatIffSub.mpr hy, ?_⟩
    exact funext fun j => funext fun k =>
      (congrFun (arithmeticActionIdentity_107 t (fun i k => y k i) k) j).trans (congrFun (hyx k) j)
  · obtain ⟨z, hz, rfl⟩ := Sub.specIffTop.mp h
    exact iffFlatIffSub.mpr fun k =>
      Sub.specIffTop.mpr ⟨_, iffFlatIffSub.mp hz k, (arithmeticActionIdentity_107 t z k).symm⟩

def appToFun (M : SubmoduleSystem.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.existsSubalgebraAlgebraicIndependent κ) where
  app _ _ :=
    { toFun := subInProof_116 κ
      map_sup' A B := flat.injective <| by simp [flatEqSub, Sub.subIdentity_10]
      map_inf' A B := flat.injective <| by simp [flatEqSub, Sub.subIdentity_8]
      map_top' := flat.injective <| by simp [flatEqSub]
      map_bot' := flat.injective <| by simp [flatEqSub] }
  app_map := subEq_4
  app_comap := comapSubmoduleIdentity_64
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable (M : FiniteMassSubmoduleSystem.{u} R) (κ : Type) [Fintype κ]
open SubmoduleSystem

theorem relGt_6 : SubmoduleSystemRelSubRelMapData_2 (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ) fun A B => M.rel (flat A) (flat B) where
  relEqZero h := M.rel_eq_zero_of_le (flat.monotone h)
  hRelIdentity A B := by simpa using M.rel_inf (flat A) (flat B)
  rel_add hCB hBA := M.rel_add (flat.monotone hCB) (flat.monotone hBA)
  rel_map t A B := by simpa [flat_map, flatIdentity_2] using M.rel_map (matrixInProof_307 κ t) (flat A) (flat B)

theorem relGt_10 :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ) (fun A B => M.rel (flat A) (flat B))
      (relGt_6 M κ)) where
  strict h := flat.le_iff_le.mp (M.strict h)
  complete :=
    { up := fun A hA h => by
        obtain ⟨B, h1, h2⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩
      down := fun A hA h => by
        obtain ⟨B, h1, h2⟩ :=
          M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩ }
  fin := FiniteMassSubmoduleSystem.relDistinct _ _

def existsSubalgebraAlgebraicIndependent : FiniteMassSubmoduleSystem.{u} R :=
  FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ) (fun A B => M.rel (flat A) (flat B)) (relGt_6 M κ))
    (relGt_10 M κ)

variable {M κ} [Fintype ι]

theorem flatRel (A : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ).Sub ι) : rank (M := M.existsSubalgebraAlgebraicIndependent κ) A = rank (M := M) (flat A) :=
  congrArg (fun B => (M.rel (flat A) B).toReal) flat.map_bot
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
