import P.ArithmeticMiyaokaYau.SearchProcedure.SearchProcedure
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace MemFlatMapFlatMapTheory
open MvPolynomial V.SchemeSetting SearchHeights

def pts (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem monicEqAlgebraMap (E : List SearchProcedure) (x y : ℕ → ℂ) (hy : ∀ c ∈ E, c.val (normLeBoundedContinuousFunction x y) = 0)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)) :
    ∃ θ : ℂ, IsIntegral (IntermediateField.adjoin ℚ (Set.range x)) θ ∧
      ∃ q : ℕ → Polynomial (IntermediateField.adjoin ℚ (Set.range x)), ∀ θ' : ℂ,
        Polynomial.aeval θ' (minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ) = 0 →
          ∀ c ∈ E, c.val (normLeBoundedContinuousFunction x fun i => if i < logHeightBound E then Polynomial.aeval θ' (q i) else 0) = 0 := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let S : Set ℂ := Set.range fun i : Fin (logHeightBound E) => y i
  have hint : ∀ s ∈ S, IsIntegral K s := by
    rintro _ ⟨i, rfl⟩
    exact (halg i).isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K S) := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K S)
  have hIsIntegralIdentity_6 : IsIntegral K α := IsIntegral.of_finite K α
  have hθ : IsIntegral K (α : ℂ) := hIsIntegralIdentity_6.map (IntermediateField.val _)
  have hq : ∀ i, ∃ q : Polynomial K, i < logHeightBound E → Polynomial.aeval (α : ℂ) q = y i := by
    intro i
    by_cases hi : i < logHeightBound E
    · have hmem : (⟨y i, IntermediateField.subset_adjoin K S ⟨⟨i, hi⟩, rfl⟩⟩ : IntermediateField.adjoin K S) ∈
          (Algebra.adjoin K {α} : Subalgebra K (IntermediateField.adjoin K S)) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIsIntegralIdentity_6.isAlgebraic, hα]
        exact Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨q, hq⟩ := hmem
      refine ⟨q, fun _ => ?_⟩
      have h1 : ((Polynomial.aeval α q : IntermediateField.adjoin K S) : ℂ) = y i := congrArg Subtype.val hq
      rw [← h1]
      exact Polynomial.aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin K S)) α q
    · exact ⟨0, fun h => absurd h hi⟩
  choose q hq using hq
  refine ⟨α, hθ, q, fun θ' hIcoMembership c hc => ?_⟩
  let F := IntermediateField.adjoin K {(α : ℂ)}
  let g : F := IntermediateField.AdjoinSimple.gen K (α : ℂ)
  let v : ℕ → F := valuationBound (fun j => algebraMap K F (pts x j)) fun i => if i < logHeightBound E then Polynomial.aeval g (q i) else 0
  have hvImpl : c.val v = 0 := by
    apply Subtype.ext
    have e := unfoldSearchProcedureGt (IntermediateField.val F) v c
    simp only [IntermediateField.coe_val] at e
    rw [ZeroMemClass.coe_zero, ← e, valuationBoundIdentity_10, ← hy c hc, spanIdentity_36]
    refine valuationBoundIdentity_27 E hc _ _ _ fun j hj => ?_
    · simp only [hj, ite_true]
      rw [← hq j hj]
      exact (Polynomial.aeval_algHom_apply (IntermediateField.val F) g (q j)).symm
  let σ : F →ₐ[K] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv K hθ).symm
    ⟨θ', (Polynomial.mem_aroots).mpr ⟨minpoly.ne_zero hθ, hIcoMembership⟩⟩
  have hσ : σ g = θ' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hθ _
  have h1 := congrArg σ hvImpl
  rw [map_zero, ← unfoldSearchProcedureGt σ, valuationBoundIdentity_10] at h1
  rw [spanIdentity_36]
  refine Eq.trans ?_ h1
  congr 1
  funext j
  unfold valuationBound
  by_cases h2 : j % 2 = 0
  · simp [h2, pts]
  · by_cases h3 : j / 2 < logHeightBound E
    · simp only [h2, h3, ite_true, ite_false]
      rw [← Polynomial.aeval_algHom_apply, hσ]
    · simp [h2, h3]

end MemFlatMapFlatMapTheory
end Arithmetic.EffectiveFormImpl
