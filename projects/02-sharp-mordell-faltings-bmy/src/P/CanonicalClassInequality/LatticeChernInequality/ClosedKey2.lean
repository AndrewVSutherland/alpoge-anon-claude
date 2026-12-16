import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace closedKey_2

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [IsAlgClosed K]
  {W σ : Type} [AddCommGroup W] [Module K W]
  (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))

omit [IsAlgClosed K] in
theorem algebraMapIdentity_578 (u : F) (φ : MvPolynomial σ F) :
    map (algebraMap F K) (u • φ) = algebraMap F K u • map (algebraMap F K) φ := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

omit [IsAlgClosed K] in
theorem algebraMapIdentity_384 (c : Ω) (φ : MvPolynomial σ F) :
    map (algebraMap F K) (c • φ) = algebraMap Ω K c • map (algebraMap F K) φ := by
  ext β
  rw [coeff_map, coeff_smul, coeff_smul, coeff_map, Algebra.smul_def, map_mul, smul_eq_mul,
    ← IsScalarTower.algebraMap_apply]

omit [IsAlgClosed K] in
theorem closedKeyEq {D D' : IsPrimeTrdegCondition K} {V : ValuationSubring K} (h : logHeightLeFinrank_2 D V = logHeightLeFinrank_2 D' V) :
    freeAlgebraLePow F G e m I D V = freeAlgebraLePow F G e m I D' V := by
  simp only [freeAlgebraLePow, SubmoduleFinrankBoundCondition_2, h]

theorem addBoundMaxIdentityMem (D : IsPrimeTrdegCondition K) (u : F) (V : ValuationSubring K) (φ : MvPolynomial σ F)
    (h : φ ∈ freeAlgebraLePow F G e m I (D + isAlgClosedIsLocalRing K {1, u}) V) (h' : u • φ ∈ freeAlgebraLePow F G e m I (D + isAlgClosedIsLocalRing K {1, u}) V) :
    φ ∈ freeAlgebraLePow F G e m I D V := by
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  have h2 := h'.2
  simp only [SubmoduleFinrankBoundCondition_2, algebraMapIdentity_578] at h1 h2 ⊢
  rw [addBound_14, maxIdentity_8] at h1 h2
  rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
  · rwa [max_eq_left hu, mul_one] at h1
  · rw [max_eq_right hu] at h2
    have hvImpl : V.valuation (algebraMap F K u) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu)
    have hu0 : algebraMap F K u ≠ 0 := fun h0 => hvImpl (by rw [h0, map_zero])
    have := smulIff (algebraMap F K u)⁻¹ (γ' := logHeightLeFinrank_2 D V) (le_of_eq ?_) h2
    · rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at this
    · rw [map_inv₀, mul_comm, mul_assoc, mul_inv_cancel₀ hvImpl, mul_one]

theorem addMembership_39 (D : IsPrimeTrdegCondition K) (u : F) (V : ValuationSubring K) (φ : MvPolynomial σ F)
    (h : φ ∈ freeAlgebraLePow F G e m I D V) (ψ : MvPolynomial σ F) (h' : ψ ∈ freeAlgebraLePow F G e m I D V) :
    φ + u • ψ ∈ freeAlgebraLePow F G e m I (D + isAlgClosedIsLocalRing K {1, u}) V := by
  refine ⟨fun α hα => ?_, ?_⟩
  · rcases Finset.mem_union.mp (support_add hα) with h1 | h1
    · exact h.1 h1
    · exact h'.1 (support_smul h1)
  · simp only [SubmoduleFinrankBoundCondition_2, map_add, algebraMapIdentity_578]
    rw [addBound_14, maxIdentity_8]
    exact add_mem (hBoundLe (le_mul_of_one_le_right' (le_max_left _ _)) subset_rfl h.2)
      (smulIff _ (by rw [mul_comm]; exact mul_le_mul' le_rfl (le_max_right _ _)) h'.2)

omit [IsAlgClosed K] in
theorem closedInProof_26 (D : IsPrimeTrdegCondition K) : ClosedImpl Ω (freeAlgebraLePow F G e m I D) := fun V =>
  ⟨⟨by simp, by simp only [SubmoduleFinrankBoundCondition_2, map_zero]; exact zero_mem _⟩,
    fun φ h ψ h' => ⟨fun α hα => by
      rcases Finset.mem_union.mp (support_add hα) with h1 | h1
      · exact h.1 h1
      · exact h'.1 h1, by simp only [SubmoduleFinrankBoundCondition_2, map_add]; exact add_mem h.2 h'.2⟩,
    fun c hc φ h => ⟨fun α hα => h.1 (support_smul hα), by
      simp only [SubmoduleFinrankBoundCondition_2, algebraMapIdentity_384]
      exact smulIff _ (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)) h.2⟩⟩

end closedKey_2

open closedKey_2 in
theorem closedKey_2 : BaseTopCondition_2 := by
  intro hL L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ W σ _ _ _ o G e M hM m I
  have := hx.closed
  have key : ∀ D, letI := idealMvPowerSeries_8 o I
      IsLocalRingIdealCondition L (freeAlgebraLePow F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω)
        fun α => mono M α + D := by
    intro D V hV φ hφ
    refine ⟨fun h0 => ?_, fun α hα => ?_⟩
    · ext β
      by_cases hβ : β ∈ I
      · simpa using h0 ⟨β, hβ⟩
      · exact (notMem_support_iff.mp fun h => hβ (hφ.1 h)).trans (by simp)
    · show V.valuation (algebraMap F K (φ.coeff α.1)) ≤ logHeightLeFinrank_2 (mono M α.1 + D) V
      rw [← coeff_map]
      refine hL L Ω K t x ht hx W σ o G e M hM V hV m D _ hφ.2 α.1 fun β hβ => ?_
      rw [coeff_map]
      by_cases hWeightNotMem : β ∈ I
      · have := hα ⟨β, hWeightNotMem⟩ hβ
        simp only [LinearMap.restrictScalars_apply, lcoeff_apply] at this
        rw [this, map_zero]
      · rw [notMem_support_iff.mp fun h => hWeightNotMem (hφ.1 h), map_zero]
  exact ⟨⟨fun D D' h V hV => closedKeyEq G e m I (h V hV),
    fun D u V φ h h' => addBoundMaxIdentityMem G e m I D u V φ h h',
    fun D u V φ h ψ h' => addMembership_39 G e m I D u V φ h ψ h',
    ⟨idealMvPowerSeries_8 o I, fun α => (lcoeff F α.1).restrictScalars Ω, key⟩⟩,
    fun D => ⟨closedInProof_26 G e m I D, key D⟩⟩

end Arithmetic.Parshin.LatticeChernInequality
