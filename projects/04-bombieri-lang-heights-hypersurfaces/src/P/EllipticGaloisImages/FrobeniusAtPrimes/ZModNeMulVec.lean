module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem zModNeMulVec {p : ℕ} [Fact p.Prime] (g : SL(2, ZMod p)) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ g.1.mulVec a ≠ a ∧ g.1.mulVec a ≠ -a := by
  by_contra! hcon
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = v 1) ∨
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = -v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = -v 1) := by
    intro v hvImpl
    have mulLeAdd : ∀ i, g.1.mulVec v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := fun i => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h : g.1.mulVec v = v
    · exact Or.inl ⟨by rw [← mulLeAdd, h], by rw [← mulLeAdd, h]⟩
    · have h' := hcon v hvImpl h
      exact Or.inr ⟨by rw [← mulLeAdd, h', Pi.neg_apply], by rw [← mulLeAdd, h', Pi.neg_apply]⟩
  have mvPolynomialInProof := key ![1, 0] (fun h => by simpa using congrFun h 0)
  have k1Impl := key ![0, 1] (fun h => by simpa using congrFun h 1)
  have k2Impl := key ![1, 1] (fun h => by simpa using congrFun h 0)
  simp at mvPolynomialInProof k1Impl k2Impl
  have hc : g.1 1 0 = 0 := by rcases mvPolynomialInProof with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hb : g.1 0 1 = 0 := by rcases k1Impl with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  rw [hb, hc, add_zero, zero_add] at k2Impl
  rcases k2Impl with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine h1 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · refine h2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end Corollaries
