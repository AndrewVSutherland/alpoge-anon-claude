module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem xEqMatrix_3 {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (periodPair_3 τ).lattice, α * ω ∈ (periodPair_3 τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : NullCondition X τ τ) : ∃ n : ℤ, X = n • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨-, hc⟩ := hX
  set α : ℂ := (X 1 0 : ℂ) * τ + X 1 1 with hα
  have hmem1Impl : α ∈ (periodPair_3 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 1 1, X 1 0, by simp [periodPair_3, hα]; ring⟩
  have hmem2Impl : α * (τ : ℂ) ∈ (periodPair_3 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 0 1, X 0 0, by simp [periodPair_3, ← hc]; ring⟩
  obtain ⟨n, hn⟩ := hτ α fun ω hω => by
    obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hω
    have e : α * ((a : ℂ) * (periodPair_3 τ).ω₁ + b * (periodPair_3 τ).ω₂) =
        a • α + b • (α * (τ : ℂ)) := by simp [periodPair_3]; ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ hmem1Impl) (Submodule.smul_mem _ _ hmem2Impl)
  have h10Impl : X 1 0 = 0 := by
    have := congrArg Complex.im hn
    simp [hα] at this
    exact this.resolve_right τ.im_pos.ne'
  have h11Impl : X 1 1 = n := by
    have := congrArg Complex.re hn
    simp [hα, h10Impl] at this
    exact_mod_cast this
  rw [hn] at hc
  have h00Impl : X 0 0 = n := by
    have := congrArg Complex.im hc
    simp at this
    exact this.resolve_right τ.im_pos.ne'
  have h01Impl : X 0 1 = 0 := by
    have := congrArg Complex.re hc
    simp [h00Impl] at this
    exact_mod_cast this
  refine ⟨n, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00Impl, h01Impl, h10Impl, h11Impl]

end Corollaries
