module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Reduce
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open IsLocalRing Polynomial Arithmetic.AbelianHeights.Dual GaussToPerfectFieldTheory
open scoped NNReal

public theorem inrInlValuationMap : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → AlgebraMapComapCondition → ComapAlgebraMapCondition_2 := by
  intro k errInProof_16 hAlgebraMapMemO _ K _ J _ s w inrInl E M hCoeffMemSubring hE coreInProof_94 hM F _ _ g x₀ ζ hx₀ hζ hPowIdentity_17
  classical
  obtain ⟨hvalImpl, T, hB, hG⟩ := hAlgebraMapMemO K J s w inrInl E M hCoeffMemSubring hE coreInProof_94 hM F g x₀ ζ hx₀ hζ hPowIdentity_17
  set v : Valuation F ℝ≥0 := w.comap ζ with hvdef
  set u : Valuation K ℝ≥0 := v.comap (algebraMap K F) with hudef
  have hc : ∀ c, v (algebraMap K F c) = u c := fun _ => rfl
  have hwc : ∀ c, w (algebraMap AlgebraicClosureCarrier ℂ c) = s.v c := ((errInProof_16 s J).2 w inrInl hCoeffMemSubring).2.1
  have hu : ∀ c, u c = s.v (algebraMap K AlgebraicClosureCarrier c) := fun c => by
    rw [← hwc]
    exact congrArg w (RingHom.congr_fun hζ c)
  have hlt : v (s.p : F) < 1 := by
    rw [← map_natCast (algebraMap K F), hc, hu, map_natCast]
    exact s.lt
  have hfix : ∀ c, u c ≤ 1 → ∃ n : ℕ, 0 < n ∧ u (c ^ s.p ^ n - c) < 1 := fun c hc1 => by
    rw [hu] at hc1
    obtain ⟨n, hn, h⟩ := (k.dualInProof_19 s).2.1 _ hc1
    exact ⟨n, hn, by rwa [hu, map_sub, map_pow]⟩
  have hT : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact Finset.sup_le fun d _ => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  have := perfectFieldInProof u v hc s.prime hlt hfix
  have := charPResidueField v s.prime hlt
  have hind := algebraicIndependent_4 u v hc T hT hG
  have := finiteDimensionalIntermediateField_4 u v hc T hT hB hG
  have htbImpl : IsTranscendenceBasis (valueEqZero_23 u v hc) (residueFieldValuationSubring v T hT) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have : Algebra.EssFiniteType (valueEqZero_23 u v hc) (ResidueField v.valuationSubring) := by
    have : Algebra.EssFiniteType (valueEqZero_23 u v hc)
        (IntermediateField.adjoin (valueEqZero_23 u v hc) (Set.range (residueFieldValuationSubring v T hT))) :=
      IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (residueFieldValuationSubring v T hT), by simp⟩
    exact Algebra.EssFiniteType.comp (valueEqZero_23 u v hc)
      (IntermediateField.adjoin (valueEqZero_23 u v hc) (Set.range (residueFieldValuationSubring v T hT))) _
  obtain ⟨S, hS, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (valueEqZero_23 u v hc)
    (ResidueField v.valuationSubring)
  have hcard : Fintype.card S = g := by
    have := hS.lift_cardinalMk_eq htbImpl
    simpa using this
  let e : Fin g ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun i : Fin g => residue_surjective ((e i : S) : ResidueField v.valuationSubring)
  let T' : Fin g → F := fun i => (z i : F)
  have hT' : ∀ i, v (T' i) ≤ 1 := fun i => (z i).2
  have hres : residueFieldValuationSubring v T' hT' = fun i => ((e i : S) : ResidueField v.valuationSubring) := funext hz
  have linearIndependentInProof_55 : AlgebraicIndependent (valueEqZero_23 u v hc) (residueFieldValuationSubring v T' hT') := by
    rw [hres]
    exact hS.1.comp e e.injective
  have hG' := residueValuationSubring u v hc T' hT' linearIndependentInProof_55
  have hAI : AlgebraicIndependent K T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hNeInProof
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNeInProof
    have h1 := hG' P
    rw [hP, map_zero] at h1
    have h2 := Finset.le_sup (f := fun d => u (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1] at h2
    exact hd ((Valuation.zero_iff u).1 (nonpos_iff_eq_zero.1 h2))
  have hB' : BijectiveOfRealCondition K T' := ((k.dualInProof_6 K F g T).2.2 hB).2.1 T' hAI
  have hsub : Subfield.closure (Set.range T') ≤ (IntermediateField.adjoin K (Set.range T')).toSubfield :=
    Subfield.closure_le.2 (IntermediateField.subset_adjoin K _)
  refine ⟨T', hB', hG', fun x => ⟨?_, fun hx => ?_⟩⟩
  · obtain ⟨c, hcx⟩ := hvalImpl x
    exact ⟨algebraMap K F c, IntermediateField.algebraMap_mem _ c, hcx⟩
  obtain ⟨y, cardInProof_146⟩ : ∃ y, residue v.valuationSubring (⟨x, hx⟩ : v.valuationSubring) = y := ⟨_, rfl⟩
  let A : Subfield (ResidueField v.valuationSubring) := Subfield.closure (Set.range (residueFieldValuationSubring v T' hT'))
  have : CharP A s.p := charPInProof_2 v s.prime hlt A
  let B : IntermediateField A (ResidueField v.valuationSubring) :=
    IntermediateField.adjoin A (Set.range (algebraMap (valueEqZero_23 u v hc) (ResidueField v.valuationSubring)))
  have hAB : Algebra.IsSeparable A B := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn, hw⟩ := powEqY u v hc hfix w w.2
    refine Polynomial.Separable.of_dvd (galois_poly_separable s.p (s.p ^ n) (dvd_pow_self _ hn.ne'))
      (minpoly.dvd A _ ?_)
    rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hw
  have hle : ∀ a ∈ IntermediateField.adjoin (valueEqZero_23 u v hc) (S : Set (ResidueField v.valuationSubring)),
      a ∈ B := by
    intro a ha
    have ha' : a ∈ (IntermediateField.adjoin (valueEqZero_23 u v hc)
      (S : Set (ResidueField v.valuationSubring))).toSubfield := ha
    rw [IntermediateField.adjoin_toSubfield] at ha'
    refine (Subfield.closure_le (t := B.toSubfield)).2 ?_ ha'
    rintro w (⟨u, rfl⟩ | hw)
    · exact IntermediateField.subset_adjoin A _ ⟨u, rfl⟩
    · have hw' : w = residueFieldValuationSubring v T' hT' (e.symm ⟨w, hw⟩) := by
        rw [hres]
        simp
      rw [hw']
      exact B.algebraMap_mem ⟨_, Subfield.subset_closure ⟨_, rfl⟩⟩
  have hBK : Algebra.IsSeparable B (ResidueField v.valuationSubring) := ⟨fun w =>
    isSeparableInProof_2 ((algebraMap (IntermediateField.adjoin (valueEqZero_23 u v hc)
      (S : Set (ResidueField v.valuationSubring))) (ResidueField v.valuationSubring)).codRestrict B
        fun a => hle a a.2) (fun _ => rfl) (Algebra.IsSeparable.isSeparable _ w)⟩
  have : Algebra.IsSeparable A (ResidueField v.valuationSubring) := Algebra.IsSeparable.trans A B _
  have hy : IsSeparable A y := Algebra.IsSeparable.isSeparable A y
  have hm0 : aeval y (minpoly A y) = 0 := minpoly.aeval A y
  have hm1 : aeval y (derivative (minpoly A y)) ≠ 0 := hy.aeval_derivative_ne_zero hm0
  choose ℓ hExpEqExpLeExp_3 hMulBound_27 using fun i : ℕ => subfieldEqA_2 v T' hT'
    ((minpoly A y).coeff i : ResidueField v.valuationSubring) ((minpoly A y).coeff i).2
  let valuationSubringMembership_2 : (v.valuationSubring)[X] := ∑ i ∈ (minpoly A y).support, monomial i (ℓ i)
  have hCoeffEqMvPolynomial : ∀ n, valuationSubringMembership_2.coeff n = if n ∈ (minpoly A y).support then ℓ n else 0 := by
    intro n
    simp [valuationSubringMembership_2, Polynomial.coeff_monomial]
  have hResidueEqMinpoly : valuationSubringMembership_2.map (residue v.valuationSubring) = (minpoly A y).map (algebraMap A _) := by
    ext n
    rw [coeff_map, coeff_map, hCoeffEqMvPolynomial]
    split_ifs with h
    · exact hMulBound_27 n
    · rw [map_zero, Polynomial.notMem_support_iff.1 h, map_zero]
  have logHeightLeFinrank : ∀ p : (v.valuationSubring)[X], residue v.valuationSubring (p.eval ⟨x, hx⟩) =
      (p.map (residue v.valuationSubring)).eval y := fun p => by
    rw [eval_map, ← cardInProof_146, eval₂_at_apply]
  have hcoe : ∀ p : (v.valuationSubring)[X], (p.map v.valuationSubring.subtype).eval x =
      ((p.eval ⟨x, hx⟩ : v.valuationSubring) : F) := fun p => by
    rw [eval_map]
    exact eval₂_at_apply v.valuationSubring.subtype (⟨x, hx⟩ : v.valuationSubring)
  refine ⟨valuationSubringMembership_2.map v.valuationSubring.subtype, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_map, hCoeffEqMvPolynomial]
    split_ifs
    · exact hsub (hExpEqExpLeExp_3 i)
    · rw [map_zero]
      exact zero_mem _
  · rw [coeff_map]
    exact (valuationSubringMembership_2.coeff i).2
  · rw [hcoe, ← GaussToPerfectFieldTheory.residueIff, logHeightLeFinrank, hResidueEqMinpoly, eval_map_algebraMap]
    exact hm0
  · rw [derivative_map, hcoe]
    refine oneIdentity_41 v _ ?_
    rw [logHeightLeFinrank, ← derivative_map, hResidueEqMinpoly, derivative_map, eval_map_algebraMap]
    exact hm1


end Arithmetic.AbelianHeights.RelativeForm
