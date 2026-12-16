module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionGCondition
open Module Arithmetic.V.EffectiveForm

private theorem aevalEqPolynomial_3 {m : ℕ} {H : MvPolynomial Unit ℤ} (hH : H ≠ 0)
    (hb : Bounded m H) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ m ∧
      ∀ (E : Type) [CommRing E] (t : E),
        MvPolynomial.aeval (fun _ : Unit => t) H = Polynomial.aeval t p := by
  refine ⟨MvPolynomial.uniqueAlgEquiv ℤ Unit H,
    fun h => hH ((MvPolynomial.uniqueAlgEquiv ℤ Unit).injective (by rw [map_zero]; exact h)), ?_,
    fun E _ t => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h0
    have hn' := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h0)
    simp only [Finsupp.sum_single_index] at hn'
    exact absurd (hn'.trans hb.1) (not_le.2 hn)
  · have h : (Polynomial.aeval t).comp (MvPolynomial.uniqueAlgEquiv ℤ Unit).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => t) :=
      MvPolynomial.algHom_ext fun _ => by simp
    exact (AlgHom.congr_fun h H).symm

private theorem isIntegralLeM {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
    {m : ℕ} {t : E} (ht : Exceptional m fun _ : Unit => t) :
    IsIntegral k t ∧ finrank k (IntermediateField.adjoin k {t}) ≤ m := by
  obtain ⟨H, hH0, hb, hz⟩ := ht
  obtain ⟨p, hp0, hpd, logHeightLeFinrank⟩ := aevalEqPolynomial_3 hH0 hb
  set q := p.map (algebraMap ℤ k)
  have hq0Impl : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 hp0
  have hqt : Polynomial.aeval t q = 0 := by rw [Polynomial.aeval_map_algebraMap, ← logHeightLeFinrank, hz]
  have hint : IsIntegral k t := IsAlgebraic.isIntegral ⟨q, hq0Impl, hqt⟩
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k t hq0Impl hqt)).trans
    (Polynomial.natDegree_map_le.trans hpd)

theorem finiteDimensionalLeCard {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {e : ℕ}
    {V : Finset E} (hV : CardExceptionalCondition e V) :
    FiniteDimensional k (IntermediateField.adjoin k (V : Set E)) ∧
      finrank k (IntermediateField.adjoin k (V : Set E)) ≤ e ^ e := by
  classical
  have key : ∀ s : Finset E, s ⊆ V → FiniteDimensional k (IntermediateField.adjoin k (s : Set E)) ∧
      finrank k (IntermediateField.adjoin k (s : Set E)) ≤ e ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.coe_empty, IntermediateField.adjoin_empty]
      exact ⟨inferInstance, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨hfin, hle⟩ := ih ((Finset.subset_insert a s).trans hs)
      obtain ⟨hint, hdegImpl⟩ :=
        isIntegralLeM (k := k) (hV.2 a (hs (Finset.mem_insert_self a s)))
      have heq : IntermediateField.adjoin k ((insert a s : Finset E) : Set E) =
          IntermediateField.adjoin k {a} ⊔ IntermediateField.adjoin k (s : Set E) := by
        rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union]
      have : FiniteDimensional k (IntermediateField.adjoin k {a}) :=
        IntermediateField.adjoin.finiteDimensional hint
      rw [heq, Finset.card_insert_of_notMem ha, pow_succ']
      exact ⟨inferInstance, (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul hdegImpl hle)⟩
  obtain ⟨hfin, hle⟩ := key V subset_rfl
  refine ⟨hfin, hle.trans ?_⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [Nat.le_zero.1 hV.1]
  · exact Nat.pow_le_pow_right he hV.1

theorem finiteDimensionalLeFinrank_6 {k E : Type} [Field k] [Field E] [Algebra k E] (F F' : IntermediateField k E)
    [FiniteDimensional k F] [FiniteDimensional k F'] :
    FiniteDimensional k (F ⊔ F' : IntermediateField k E) ∧
      finrank k (F ⊔ F' : IntermediateField k E) ≤ finrank k F * finrank k F' :=
  ⟨inferInstance, IntermediateField.finrank_sup_le F F'⟩

theorem finrankLeG {S : UltrafilterTendstoTendstoCharZero} {g : ℕ} {θ : S.k} (h : S.GenCardCondition g θ) : finrank ℚ S.k ≤ g := by
  obtain ⟨_, ⟨htop, ⟨μ, hμ0, arithmeticEffectiveForm_60, hAevalGt_4⟩, -⟩, -⟩ := h
  rw [← IntermediateField.finrank_top', ← htop]
  exact (isIntegralLeM (k := ℚ) ⟨μ, hμ0, arithmeticEffectiveForm_60, hAevalGt_4⟩).2

end Corollaries.LogCotangent.PointConditionGCondition
