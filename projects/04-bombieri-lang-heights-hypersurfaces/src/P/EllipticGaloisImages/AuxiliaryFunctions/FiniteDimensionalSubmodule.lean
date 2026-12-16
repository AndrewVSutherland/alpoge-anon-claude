module
public import P.EllipticGaloisImages.AuxiliaryFunctions.CoreMatrixZModSubringQParamData
public import P.EllipticGaloisImages.AuxiliaryFunctions.Submodule

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

theorem finiteDimensionalSubmodule {ι : Type}
    (f : ι → ℍ → ℂ) (A : ℕ)
    (hf : ∀ i (g : SL(2, ℤ)), ∃ φ : ℕ → ℂ, MDiffHasSumCondition p A (fun τ => f i (g • τ)) φ)
    (hlev : ∀ i (g : SL(2, ℤ)), g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, f i (g • τ) = f i τ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : Submodule.span ℂ (Set.range f) ≤ ModularForm.submoduleInProof_321 p A := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun γ hγ τ => hlev i γ ?_ τ, fun γ => ?_⟩
    · have h1 := congrArg Subtype.val (CongruenceSubgroup.Gamma_mem'.mp hγ)
      simpa using h1
    · obtain ⟨φ, -, hφ⟩ := hf i γ
      exact ⟨φ, fun τ => by simpa using hφ τ⟩
  have hfin : FiniteDimensional ℂ (ModularForm.submoduleInProof_321 p A) := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
    exact (ModularForm.rankLeGamma hp A).trans_lt
      (by exact_mod_cast Cardinal.natCast_lt_aleph0)
  exact Submodule.finiteDimensional_of_le hle

end Corollaries
