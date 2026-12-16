module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ExistsAdjoinRangeEqRangeAevalTotal
public import P.VarietiesOverNumberFields.PlacesAndVarieties.NotLeNatDegree

@[expose] public section
namespace Arithmetic.CompleteVarieties

private theorem existsAlgebraMapAdjoin {k K ι : Type} [Field k] [Field K] [Algebra k K] {b : ι → K}
    {f : K} (hf : IsIntegral (Algebra.adjoin k (Set.range b)) f) : ∃ e, ValuationSubringAlgebraMapCondition_9 k b e f := by
  classical
  obtain ⟨p, hpmImpl, hp⟩ := hf
  have hc : ∀ j, ∃ e, ValuationSubringAlgebraMapCondition_9 k b e ((p.map (algebraMap (Algebra.adjoin k (Set.range b)) K)).coeff j) :=
    fun j => by
      rw [Polynomial.coeff_map]
      exact IsTranscendenceBasisMvPolynomial.existsAdjoinRangeEqRangeAevalTotal (p.coeff j).2
  choose e he using hc
  refine ⟨(Finset.range (p.natDegree + 1)).sup e,
    IsTranscendenceBasisMvPolynomial.notLeNatDegree (hpmImpl.map (algebraMap _ K)) ?_ fun j => ?_⟩
  · rw [Polynomial.eval_map]
    exact hp
  · by_cases hj : j ≤ p.natDegree
    · exact IsTranscendenceBasisMvPolynomial.powLePowRight
        (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) (he j)
    · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero]
      intro O _ B _ _
      simp

theorem ofFiniteIsAlgebraic : IsTranscendenceBasisMvPolynomial := by
  intro k K ι _ _ _ _ n τ b hτ
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range τ)) K := hτ.isAlgebraic
  obtain ⟨y, hy0, hy⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin k (Set.range τ)) (Finset.univ.image b)
  have hint : ∀ i, ∃ e, ValuationSubringAlgebraMapCondition_9 k τ e ((y : K) * b i) := fun i => by
    have h := hy (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
    rw [Algebra.smul_def] at h
    exact existsAlgebraMapAdjoin h
  choose e he using hint
  have hmem : (y : K) ∈ (MvPolynomial.aeval (R := k) τ).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval k τ]
    exact y.2
  obtain ⟨q, hq⟩ := hmem
  replace hq : MvPolynomial.aeval τ q = (y : K) := hq
  refine ⟨q, Finset.univ.sup e, ?_, fun i => ?_⟩
  · rintro rfl
    apply hy0
    ext
    simp [← hq]
  · rw [hq]
    exact IsTranscendenceBasisMvPolynomial.powLePowRight (Finset.le_sup (Finset.mem_univ i)) (he i)

end Arithmetic.CompleteVarieties
