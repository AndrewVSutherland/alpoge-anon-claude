module
public import P.ThetaNullHeights.PDerivationLifts.InfiniteConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

variable {k : Type} [Field k] {R σ Λ : Type} [CommRing R] [Algebra k R] [Fintype Λ]

private theorem evalEqAlgebraMap_13 {A : Type} [CommRing A] (x : R →+* A) (t : σ → A) (c : Λ → k)
    (Q : Λ → MvPolynomial σ R) :
    eval₂ x t (∑ l, c l • Q l) = ∑ l, x (algebraMap k R (c l)) * eval₂ x t (Q l) := by
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← algebraMap_smul R (c l) (Q l), smul_eq_C_mul, eval₂_mul, eval₂_C]

private theorem sumGt_57 {𝒮 : UltrafilterTendstoTendstoCharZero k} {𝒜 : GenIndexLocRedData 𝒮} {p : ℕ}
    {P : Λ → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hP : ∀ l, 𝒜.WittVectorMvPolynomialCondition p (P l))
    (c : Λ → k) : 𝒜.WittVectorMvPolynomialCondition p fun f => ∑ l, c l • P l f where
  totalDegree_le f := (totalDegree_finsetSum _ _).trans <|
    Finset.sup_le fun l _ => (totalDegree_smul_le _ _).trans ((hP l).totalDegree_le f)
  coeff_mem f I := by
    by_cases h : ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.expBound p
    · obtain ⟨d, hd⟩ := h
      refine Or.inr ⟨d, hd, ?_⟩
      rw [coeff_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [coeff_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain h0 | ⟨d', hd', hmem⟩ := (hP l).coeff_mem f I
      · exact h0 ▸ Submodule.zero_mem _
      · obtain rfl : d' = d := by exact_mod_cast add_right_cancel (hd'.trans hd.symm)
        exact hmem
    · refine Or.inl ?_
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      obtain h0 | ⟨d', hd', -⟩ := (hP l).coeff_mem f I
      · rw [coeff_smul, h0, smul_zero]
      · exact (h ⟨d', hd'⟩).elim
  translate f A _ x t z := by
    simp only [evalEqAlgebraMap_13, (hP _).translate]
  cross A _ x δ hx hδ f f' := by
    simp only [UltrafilterTendstoTendstoCharZero.valueImpl, evalEqAlgebraMap_13, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hP l).cross A x δ hx hδ f f'
    simp only [UltrafilterTendstoTendstoCharZero.valueImpl] at this
    rw [mul_left_comm, this, mul_left_comm]

theorem evalRed : InfiniteConditionCondition := by
  intro coeffMem coeffMem_2 p _ k _ _ _ 𝒮 𝒜 D _ A _ _ x t f hreg hjacImpl
  obtain ⟨P, hsecImpl, hnz⟩ := coeffMem_2 p k 𝒮 𝒜
  obtain ⟨c, hc⟩ := coeffMem k 𝒮.RankFuncCarrier D A (fun j l => eval₂ (x j : 𝒮.Red →+* A j) (t j)
    (P l (f j))) fun j hzeroImpl => by
      obtain ⟨l, hl⟩ := hnz (A j) (x j) (t j) (f j) (hreg j) (hjacImpl j)
      exact hl (congrFun hzeroImpl l)
  refine ⟨fun g => ∑ l, c l • P l g, sumGt_57 hsecImpl c, fun j => ?_⟩
  convert hc j using 1
  simp [Algebra.smul_def]

end Arithmetic.AbelianHeights.PDerivationLifts
