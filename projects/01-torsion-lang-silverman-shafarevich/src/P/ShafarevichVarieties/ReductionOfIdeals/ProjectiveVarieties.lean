import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.D

theorem SubmoduleFinrankCondition.valuationConditionIff {E ι : Type} [Field E] [CharZero E] {t : ℕ} (x : ι → E) (ψ : Fin t → MvPolynomial ι ℚ) :
    ∃ 𝒯 : Set (Set E), 𝒯.Finite ∧ ∀ O : ValuationSubring E, Over ℚ O → ((∃ T ∈ 𝒯, T ⊆ O) ↔ ValuationCondition ψ O x) := by
  refine ⟨(fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, (Set.toFinite _).image _,
    fun O pMemIdeal => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩⟩
  · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
    have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact pMemIdeal c
      | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
    have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
    rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
    exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
  · rw [z, map_zero] at e
    exact zero_ne_one e
  · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])

theorem SubmoduleFinrankCondition.isAlgebraicIntermediateField_3 {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial

theorem projectiveVarieties_15 : SmoothHypersurfacesBGtSummandData → (∀ a, 0 < a → ProjectiveVarietiesCondition_4 a 0) → AddSubmonoidEtaleCoordinates → ProjectiveVarieties.MvPolynomialIsHomogeneousCondition_6 → ProjectiveVarietiesCondition_18 → ∀ a, 0 < a → CharZeroMvPolynomialCondition_13 a 0 := by
  intro o hm cl fib fpImpl a ha s N n d t E _ _ x ψ top aMemIntermediateField valuationLtOne
  obtain ⟨𝒯, fin, hT⟩ := SubmoduleFinrankCondition.valuationConditionIff x ψ
  obtain ⟨c', θ, toSubmoduleInProof_2, tor⟩ := hm a ha N n d (CardZModCondition s N d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, algebraicIndependentElim, pairIdentity, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 toSubmoduleInProof_2 ℚ E (elimInrMonomial x) 𝒯 ((hC E _).2 aMemIntermediateField) fin
    fun T q O pMemIdeal l => ⟨_, 1, valuationLtOne O ((hT O pMemIdeal).1 ⟨T, q, l⟩), (o.aevalInProof _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, fpImpl E _ t p m x ψ τ f top algebraicIndependentElim pairIdentity fun O pMemIdeal => by simpa only [hT O pMemIdeal] using fr O pMemIdeal,
    fun α => SubmoduleFinrankCondition.isAlgebraicIntermediateField_3 _ _ _ _ (ga α)⟩

end ProjectiveVarieties.D
