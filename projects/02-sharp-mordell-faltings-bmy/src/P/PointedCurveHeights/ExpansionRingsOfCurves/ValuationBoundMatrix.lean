import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace valuationBoundMatrix

theorem lamInProof_57 {R K : Type} [CommRing R] [Field K] [Algebra R K] {𝒜 : Set (Subalgebra R K × K)}
    {S T : Set (ValuationSubring K)} (h : lamInProof 𝒜 T) (hST : S ⊆ T) : lamInProof 𝒜 S := by
  intro c hc
  obtain ⟨J, hJImpl, hu⟩ := h c hc
  exact ⟨J, fun f hf P hP hcP => hJImpl f hf P (hST hP) hcP, hu⟩

theorem isDiscreteValuationRingNeTop {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (O : ValuationSubring F)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  have hOeq : O = (w.maximalIdeal.valuation F).valuationSubring := by
    ext a
    rw [hO, Valuation.mem_valuationSubring_iff, ← w.norm_embedding_eq,
      NumberField.FinitePlace.norm_embedding',
      ← NNReal.coe_one, NNReal.coe_le_coe,
      WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  subst hOeq
  show IsDiscreteValuationRing (w.maximalIdeal.valuation F).integer
  infer_instance

end valuationBoundMatrix

theorem valuationBoundMatrix : GenusConditionCondition_11 := by
  intro b valuationBoundMatrix_2 valuationBound_4 matrixInProof_6 ta F _ _ P w O j hO hj hgood
  have := valuationBoundMatrix.isDiscreteValuationRingNeTop w O hO
  obtain ⟨𝒳, Z, t, i, z, hsmImpl, hprop, hpb, hci, het, hpre⟩ := hgood
  obtain ⟨hint, e, he, hloc⟩ := matrixInProof_6 F P.C O 𝒳 t i hsmImpl hpb
  have := b.dimensionInProof_21 F P.C O 𝒳 t i hsmImpl hpb
  obtain ⟨𝒜, hByIdentity_32, primeFactorsInProof_6⟩ := ta O P.C.field 𝒳 Z t z e (fun a => by rw [he a]; rfl)
  obtain ⟨-, -, hgen, ePImpl, hEqnEqBy⟩ := b.words' F P.C
  obtain ⟨eL, hELeL⟩ := (b.dimensionInProof_2 F P.C).2
  have hring : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing y →
      W = (eL y).1 :=
    fun y W hW => ValuationSubring.toSubring_injective (hW.trans (hELeL y).1.symm)
  have hinj : ∀ y y' : P.C.X, localRing y = localRing y' → y = y' := by
    intro y y' h
    apply eL.injective
    exact Subtype.ext (ValuationSubring.toSubring_injective
      ((hELeL y).1.trans (h.trans (hELeL y').1.symm)))
  refine valuationBoundMatrix_2 F P.C.field P.C.genus w O j hO hgen hj.1 𝒜 (ePImpl P.x).1 (valuationSubringFunctionField (P.Δ : Set P.C.X)) hByIdentity_32
    (fun f => (hj.2 f).trans (by rw [← hEqnEqBy P.x]; exact Iff.rfl)) ?_ ?_ ?_ ?_
  · refine Set.Finite.subset (P.Δ.finite_toSet.biUnion
      (t := fun y => {W : ValuationSubring P.C.field | W.toSubring = localRing y})
      fun y _ => Set.Subsingleton.finite fun W₁ h₁ W₂ h₂ =>
        ValuationSubring.toSubring_injective (h₁.trans h₂.symm)) ?_
    rintro W ⟨y, hy, hW⟩
    exact Set.mem_biUnion hy hW
  · rintro ⟨y, hy, hW⟩
    have := hinj _ _ ((hEqnEqBy P.x).symm.trans hW)
    exact P.off (this ▸ hy)
  · rintro W ⟨y, hy, hW⟩
    refine ⟨?_, ((valuationBound_4 F P.C y W hW).2.1).1 (P.closed y hy)⟩
    rw [hring y W hW]
    exact (eL y).2
  · refine valuationBoundMatrix.lamInProof_57 primeFactorsInProof_6 ?_
    have key : ∀ y ∈ (insert P.x.valuationLtOne_4 (P.Δ : Set P.C.X)), ∀ W : ValuationSubring P.C.field,
        W.toSubring = localRing y →
          ∃ y' ∈ Set.range z, (W : Set P.C.field) = e '' localRing y' := by
      intro y hy W hW
      have hy' : y ∈ i ⁻¹' Set.range z := by rw [hpre]; simpa using hy
      refine ⟨i y, hy', ?_⟩
      rw [hloc y, ← hW]
      rfl
    rintro W hW
    rcases hW with rfl | ⟨y, hy, hW⟩
    · exact key P.x.valuationLtOne_4 (Set.mem_insert _ _) _ (hEqnEqBy P.x)
    · exact key y (Set.mem_insert_of_mem _ hy) W hW

end Arithmetic.SmoothCurve
