module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ProductSubmodules
public import P.Framework.SubmoduleSystems.MeasuredSystems.KillScalar
import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem GeneratedBy.subEqSubmoduleSystem {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι}
    (h : GeneratedBy 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.pi U ⊓ Sub.comap k ⊥).map p :=
  CompLeftFromRowsTheory.SubMatrixLowRelEqCases.fin (CompLeftFromRowsTheory.genBot_2 h)
end SubmoduleSystem
theorem SubmoduleSystem.Hom.sizeBound {R : Type} [CommRing R] {M N P : SubmoduleSystem.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  choose g hg using hs
  have hf : ∀ ι [Fintype ι] (A : M.Sub ι), ψ.app ι (g ι (φ.app ι A)) = ψ.app ι A :=
    fun ι _ A => hk ι _ _ (hg ι _)
  have H : ∀ ι [Fintype ι], ∃ h : BoundedLatticeHom (N.Sub ι) (P.Sub ι),
      ∀ A, h (φ.app ι A) = ψ.app ι A := by
    intro ι _
    refine ⟨{ toFun := fun B => ψ.app ι (g ι B)
              map_sup' := ?_
              map_inf' := ?_
              map_top' := ?_
              map_bot' := ?_ }, fun A => hf ι A⟩
    · intro a b
      obtain ⟨A, rfl⟩ : ∃ A, φ.app ι A = a := ⟨_, hg ι a⟩
      obtain ⟨B, rfl⟩ : ∃ B, φ.app ι B = b := ⟨_, hg ι b⟩
      rw [← SupHomClass.map_sup (φ.app ι), hf, hf, hf, SupHomClass.map_sup]
    · intro a b
      obtain ⟨A, rfl⟩ : ∃ A, φ.app ι A = a := ⟨_, hg ι a⟩
      obtain ⟨B, rfl⟩ : ∃ B, φ.app ι B = b := ⟨_, hg ι b⟩
      rw [← InfHomClass.map_inf (φ.app ι), hf, hf, hf, InfHomClass.map_inf]
    · rw [← TopHomClass.map_top (φ.app ι), hf, TopHomClass.map_top]
    · rw [← BotHomClass.map_bot (φ.app ι), hf, BotHomClass.map_bot]
  choose h hh using H
  refine ⟨{ app := h, app_map := ?_, app_comap := ?_ }, fun ι _ A => hh ι A⟩
  · intro ι κ _ _ t B
    obtain ⟨A, rfl⟩ : ∃ A, φ.app ι A = B := ⟨_, hg ι B⟩
    rw [← φ.app_map, hh, hh, ψ.app_map]
  · intro ι κ _ _ t B
    obtain ⟨A, rfl⟩ : ∃ A, φ.app κ A = B := ⟨_, hg κ B⟩
    rw [← φ.app_comap, hh, hh, ψ.app_comap]

end ArithmeticProofFramework
