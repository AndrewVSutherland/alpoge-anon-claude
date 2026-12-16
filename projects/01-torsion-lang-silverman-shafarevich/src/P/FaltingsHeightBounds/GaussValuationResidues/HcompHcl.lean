module
public import P.FaltingsHeightBounds.GaussValuationExtensions.HaveICharZero
public import P.FaltingsHeightBounds.NeronModels.ValuationSubring

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace ValuationNumberFieldCondition
open NumberField IsDedekindDomain Polynomial
open scoped NNReal

variable {L' K' F : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Field F] [Algebra AlgebraicClosureCarrier F]

theorem comapValuationSubring_2 {g : ℕ} (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (a' : L' →+* AlgebraicClosureCarrier) (ψ' : K' →+* F)
    (w' : HeightOneSpectrum (𝓞 L')) (T' : Fin g → K')
    (hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap AlgebraicClosureCarrier F (a' c)) (hw' : s.HermiteCondition a' w')
    (hG : ContinuousOnPtsCondition s.v v (ψ' ∘ T')) : MvPolynomialAevalCondition_9 w' T' (v.comap ψ').valuationSubring := by
  intro P
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have logHeightLeFinrank : ψ' (MvPolynomial.aeval T' P) = MvPolynomial.aeval (ψ' ∘ T') (P.map a') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    ext c
    exact hsq c
  rw [logHeightLeFinrank, hG, Finset.sup_le_iff, MvPolynomial.support_map_of_injective _ a'.injective]
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · rw [← hw']
      simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le_one
  · intro h d _
    rw [MvPolynomial.coeff_map, hw']
    exact h d

end ValuationNumberFieldCondition

open ValuationNumberFieldCondition Polynomial in
theorem ValuationNumberFieldCondition.hcompHcl_2 (hL : ValuationNumberFieldCondition_2) : ArithmeticAbelianHeightsCondition_331 := by
  classical
  intro baseInProof_25 hclInProof powLePowRight_3 L K F _ _ _ _ _ _ a ψ hclImpl g s v T φ hE
  obtain ⟨L', K', _, _, _, _, _, b, a', ψ', hcomp, hab, hcl', hψ, hS, hvalImpl⟩ :=
    hL baseInProof_25 powLePowRight_3 L K F a ψ hclImpl g s v T (insert φ (Finset.univ.image T)) hE.place hE.frame.basis
  obtain ⟨w', hw'⟩ := (hclInProof L' a').2.1 s
  have hTr : ∀ i, T i ∈ Set.range ψ' := fun i => hS (by simp)
  choose T' hT' using hTr
  obtain ⟨φ', hφ'⟩ := hS (Finset.mem_insert_self _ _)
  have hTT : ψ' ∘ T' = T := funext hT'
  have hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap AlgebraicClosureCarrier F (a' c) := fun c => congrArg (· c) hcl'.1
  set O := (v.comap ψ').valuationSubring with latticeInProof_22
  have hO : ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1 := fun x => by
    rw [latticeInProof_22, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have hEqImpl := Valuation.isEquiv_valuation_valuationSubring (v.comap ψ')
  have hbasis : BijectiveOfRealCondition L' T' := ((baseInProof_25 L' K' F a' ψ' hcl' g φ' T').1).2 (by rw [hTT]; exact hE.frame.basis)
  have mvPolynomialInProof_1021 : MvPolynomialAevalCondition_9 w' T' O :=
    comapValuationSubring_2 s v a' ψ' w' T' hsq hw' (by rw [hTT]; exact hE.algebraicIndependentIdentity)
  have hValuationIdentity_126 : ∀ x : K', ∃ c : L', O.valuation x = O.valuation (algebraMap L' K' c) := by
    intro x
    obtain ⟨c, hc⟩ := hvalImpl x
    refine ⟨c, (hEqImpl.val_eq).1 ?_⟩
    rw [Valuation.comap_apply, Valuation.comap_apply, hsq, hE.place.const, hc]
  have hres : ∀ x ∈ O, ∃ q : K'[X], (∀ i, q.coeff i ∈ O ∧
      q.coeff i ∈ IntermediateField.adjoin L' (Set.range T')) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hqc, hq0Impl, hq1Impl⟩ := hE.mvPolynomialInProof_17 (ψ' x) ((hO x).1 hx)
    have hclImpl : Subfield.closure (Set.range T) = (Subfield.closure (Set.range T')).map ψ' := by
      rw [RingHom.map_field_closure, ← Set.range_comp, hTT]
    have hlift : q ∈ Polynomial.lifts ψ' := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have h := (hqc n).1
      rw [hclImpl] at h
      obtain ⟨d, -, hd⟩ := h
      exact ⟨d, hd⟩
    obtain ⟨q', rfl⟩ := Polynomial.mem_lifts _ |>.1 hlift
    refine ⟨q', fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hO, ← Polynomial.coeff_map]
      exact (hqc i).2
    · have h := (hqc i).1
      rw [Polynomial.coeff_map, hclImpl] at h
      obtain ⟨d, hd, hde⟩ := h
      rw [← ψ'.injective hde]
      exact (Subfield.closure_le.2 fun y hy => IntermediateField.subset_adjoin L' _ hy) hd
    · rw [← map_one O.valuation, ← hEqImpl.lt_iff_lt, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      rwa [map_one]
    · rw [← map_one O.valuation, ← hEqImpl.val_eq, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map]
      rwa [map_one]
  obtain ⟨O', hO', hchart⟩ :=
    Neron.valuationSubringInProof_21 L' K' g w' O T' hbasis.1 hbasis.2 mvPolynomialInProof_1021 hValuationIdentity_126 hres
  refine ⟨L', K', _, _, _, _, _, b, a', ψ', w', O', T', φ', hcomp, hab, hcl', hψ, hw', hchart, hTT, hφ', fun x => ?_⟩
  rw [← SetLike.mem_coe, hO']
  exact hO x

public theorem hcompHcl : ArithmeticAbelianHeightsCondition_331 := ValuationNumberFieldCondition.hcompHcl_2 ValuationNumberFieldCondition.haveICharZero_4

end Arithmetic.AbelianHeights.Dual
