module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function
universe u

variable {R : Type} [CommRing R]

structure SubmoduleSystemSubSubmoduleData (M : SubmoduleSystem.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  subInProof_121 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  hComapSubmoduleEqComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    ψ (B.comap t) = (ψ B).comap (arithmeticAction F t)
  matrixSub_12 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (arithmeticAction F t) ⊔ ψ (⊥ : M.Sub κ)

namespace SubmoduleSystemSubSubmoduleData
variable {M : SubmoduleSystem.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : SubmoduleSystemSubSubmoduleData M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem infEqLeftLe {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B :=
  inf_eq_left.mp (by rw [← subInProof_121, inf_eq_left.mpr h])

theorem subEqTop_21 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.comapSubmoduleEqTop (⊥ : M.Sub Unit), hComapSubmoduleEqComap, arithmeticActionEqZero_2, Submodule.comap_zero]

private theorem infIdentity_9 {J : Type} (s : Finset J) (A : J → M.Sub ι) :
    P.ψ (s.inf A) = s.inf fun j => P.ψ (A j) :=
  map_finset_inf (⟨⟨P.ψ, P.subInProof_121⟩, P.subEqTop_21⟩ : InfTopHom (M.Sub ι) _) s A

def cardEqLinearMap : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem subIff_50 {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.cardEqLinearMap := by
  rw [← Sub.subEqBot_8 (ι := ι), Sub.powEqENNReal, infIdentity_9]
  simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_const, hComapSubmoduleEqComap,
    Submodule.mem_comap, arithmeticActionIdentity_7]
  rfl

abbrev W : Type u := F ⧸ P.cardEqLinearMap

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.cardEqLinearMap.mkQ.compLeft α

theorem surjectiveInProof_24 (α : Type) : Surjective (P.q α) :=
  (Submodule.mkQ_surjective P.cardEqLinearMap).comp_left

theorem linearMapEqSub : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  simp [q, Submodule.Quotient.mk_eq_zero, subIff_50, funext_iff]

theorem arithmeticActionIdentity_25 (t : Matrix κ ι R) (v : ι → F) : P.q κ (arithmeticAction F t v) = arithmeticAction P.W t (P.q ι v) := by
  funext k
  simp [q, arithmeticActionEqSum, map_sum, map_smul]

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comapIdentity_26 (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, linearMapEqSub, sup_eq_left.mpr (P.infEqLeftLe bot_le)]

theorem iffComapIdentitySubmodule {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← Submodule.mem_comap, comapIdentity_26]

theorem iffSubmoduleMapLeIffLeComap {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B :=
  ⟨fun h => by simpa only [comapIdentity_26] using Submodule.comap_mono (f := P.q ι) h, Submodule.map_mono⟩

theorem subEqBot_20 : P.φ (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr P.linearMapEqSub.ge)

theorem subEqTop_20 : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, subEqTop_21, Submodule.map_top, LinearMap.range_eq_top.mpr (P.surjectiveInProof_24 ι)]

theorem surjectiveSubmoduleEq (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B :=
  Submodule.comap_injective_of_surjective (P.surjectiveInProof_24 ι) (by simp [comapIdentity_26, subInProof_121])

theorem comapSubmoduleEqComap_3 (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.comap t) = (P.φ B).comap (arithmeticAction P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.surjectiveInProof_24 ι w
  simp only [Submodule.mem_comap, ← arithmeticActionIdentity_25, iffComapIdentitySubmodule, hComapSubmoduleEqComap]

theorem arithmeticActionIdentity_123 (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (arithmeticAction P.W t) := by
  refine le_antisymm ((Submodule.map_mono (P.matrixSub_12 t A)).trans ?_) ?_
  · have h : P.q κ ∘ₗ arithmeticAction F t = arithmeticAction P.W t ∘ₗ P.q ι := LinearMap.ext (P.arithmeticActionIdentity_25 t)
    rw [Submodule.map_sup, ← Submodule.map_comp, h, Submodule.map_comp]
    exact sup_le le_rfl (P.subEqBot_20.trans_le bot_le)
  · rw [Submodule.map_le_iff_le_comap, ← comapSubmoduleEqComap_3]
    exact Submodule.map_mono (P.infEqLeftLe (Sub.comapSubmoduleIff.mp le_rfl))

theorem _root_.ArithmeticProofFramework.ElimCompMapPullTheory.directSumSubmodulesIdentity_11 {W : Type u} [AddCommGroup W] [Module R W]
    [DecidableEq ι] (A B : Submodule R (ι → W)) :
    A ⊔ B = (directSum A B).map (arithmeticAction W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_sup, directSumSubmodulesIffInl_3, arithmeticActionIdentity_6, arithmeticActionEqEval]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩,
    fun ⟨_, ⟨ha, hb⟩, h⟩ => ⟨_, ha, _, hb, h⟩⟩

theorem directSumSubmodulesMatrixEq (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have h : A ⊔ B = (A.directSum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) :=
    Subtype.ext (by rw [Sub.subMatrixEq_2, Sub.arithmeticActionIdentity_14]; exact directSumSubmodulesIdentity_11 A.1 B.1)
  rw [h, arithmeticActionIdentity_123, Sub.directSumSubmodulesEqComap, surjectiveSubmoduleEq, comapSubmoduleEqComap_3, comapSubmoduleEqComap_3, arithmeticActionEqLinearMap_2, arithmeticActionEqLinearMap_2, directSumSubmodulesIdentity_11]
  rfl

theorem rangeGt : SubmoduleBotMemInfMemBotMemData R P.W fun α => Set.range fun A : M.Sub α => P.φ A := {
  bot_mem := fun _ _ => ⟨⊥, P.subEqBot_20⟩
  inf_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊓ B, hA ▸ hB ▸ P.surjectiveSubmoduleEq A B⟩
  sup_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊔ B, hA ▸ hB ▸ P.directSumSubmodulesMatrixEq A B⟩
  map_mem := fun t _ ⟨A, hA⟩ => ⟨A.map t, hA ▸ P.arithmeticActionIdentity_123 t A⟩
  aMemComap := fun t _ ⟨B, hB⟩ => ⟨B.comap t, hB ▸ P.comapSubmoduleEqComap_3 t B⟩ }

def cardIdentity : SubmoduleSystem.{u} R := SubmoduleSystem.subringLinearMap P.W _ P.rangeGt

def hom : M.Hom P.cardIdentity where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.directSumSubmodulesMatrixEq A B)
      map_inf' A B := Subtype.ext (P.surjectiveSubmoduleEq A B)
      map_top' := Subtype.ext P.subEqTop_20
      map_bot' := Subtype.ext P.subEqBot_20 }
  app_map t A := Subtype.ext (P.arithmeticActionIdentity_123 t A)
  app_comap t B := Subtype.ext (P.comapSubmoduleEqComap_3 t B)

theorem surjectiveApp : Surjective (P.hom.app ι) :=
  fun ⟨_, A, h⟩ => ⟨A, Subtype.ext h⟩

theorem appIff {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B :=
  P.iffSubmoduleMapLeIffLeComap

end SubmoduleSystemSubSubmoduleData
end ArithmeticProofFramework.ElimCompMapPullTheory
