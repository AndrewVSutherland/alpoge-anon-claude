import P.EffectiveVojtaInequality.TangentFormHeights.DualConditionOrderOneCenters

namespace Arithmetic.TangentFormHeights.PrimeCharPCondition
open MvPolynomial IsWeightedHomogeneousLogHeightTheory

namespace ArithmeticCondition_383

theorem aLePow_2 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (hG : MatrixDerivationCondition β m G) : MatrixDerivationCondition β n G :=
  ⟨hG.1, hG.2.1.trans hmn, fun α => (hG.2.2 α).trans hmn⟩

theorem aevalIdentity_735 {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}
    {S : MvPolynomialSmallAevalIsLeftData β x n} {v : τ → τ → F} (hvImpl : S.Dual v) {s : τ} (hs : s ∉ S.D) {G : MvPolynomial τ ℤ}
    (hG : ∀ l ∈ G.vars, l ∉ S.D) :
    ∑ l, v s l * aeval x (pderiv l G) = aeval x (pderiv s G) := by
  rw [Finset.sum_eq_single s]
  · simp [(hvImpl s hs).1 s hs]
  · intro l _ hls
    by_cases hl : l ∈ G.vars
    · simp [(hvImpl s hs).1 l (hG l hl), Ne.symm hls]
    · rw [pderiv_eq_zero_of_notMem_vars hl, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

end ArithmeticCondition_383

open ArithmeticCondition_383 in
theorem hxHbase : ArithmeticCondition_383 := by
  intro hAdd hCompInProof_10 τ F _ _ _ _ β x N E S v H hvImpl hH hHs transcendentalAlgebraMap_9 hx
  obtain ⟨H', s, hs, hVarsSubsetUniv, hHxHbase, hx', hd, hbase⟩ := hCompInProof_10 τ F β x E H hH hHs hx
  have boundedDegree_140 : s ∉ S.D := transcendentalAlgebraMap_9 s hs
  refine ⟨s, boundedDegree_140, hAdd τ F β x N _ S v H' s hvImpl (Nat.le_add_right _ _) (aLePow_2 (Nat.le_add_left _ _) hHxHbase) hx'
    boundedDegree_140 ?_ hbase⟩
  rw [aevalIdentity_735 hvImpl boundedDegree_140 fun l hl => transcendentalAlgebraMap_9 l (hVarsSubsetUniv hl)]
  exact hd

end Arithmetic.TangentFormHeights.PrimeCharPCondition
