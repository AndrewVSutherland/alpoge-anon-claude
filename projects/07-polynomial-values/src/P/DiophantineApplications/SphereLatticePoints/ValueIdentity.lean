module
public import P.DiophantineApplications.SphereLatticePoints.EtaleCoordinates

@[expose] public section

namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory

namespace EtaleCoordinates_2

theorem mulLeMax_10 {N a b : ℤ} (ha : 2 * N ≤ a ∧ a ≤ 4 * N) (hb : 2 * N ≤ b ∧ b ≤ 4 * N) :
    3 * |a - b| ≤ a + b := by
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end EtaleCoordinates_2

open EtaleCoordinates_2 in
theorem valueIdentity : EtaleCoordinates_2 := by
  intro N x hx
  have h := fun i => Finset.mem_Icc.mp (hx i)
  obtain ⟨h0, h0Impl⟩ := h 0
  obtain ⟨h1, h1Impl⟩ := h 1
  obtain ⟨h2, h2'⟩ := h 2
  obtain ⟨h3, h3Impl⟩ := h 3
  simp only [Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mulLeMax_10 (N := (N : ℤ)) (a := x 0 + x 1) (b := x 2 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 + x 1 - x 2 - x 3 = x 0 + x 1 - (x 2 + x 3) by ring]
    linarith
  · have := mulLeMax_10 (N := (N : ℤ)) (a := x 0 + x 2) (b := x 1 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 + x 2 - x 3 = x 0 + x 2 - (x 1 + x 3) by ring]
    linarith
  · have := mulLeMax_10 (N := (N : ℤ)) (a := x 0 + x 3) (b := x 1 + x 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 - x 2 + x 3 = x 0 + x 3 - (x 1 + x 2) by ring]
    linarith
  · ring

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
