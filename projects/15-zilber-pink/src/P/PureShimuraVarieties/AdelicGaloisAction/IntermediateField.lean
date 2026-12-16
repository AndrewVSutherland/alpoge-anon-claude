import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition
import P.PureShimuraVarieties.AdelicGaloisAction.ExistsIso
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Polynomial Complex ComplexConjugate NumberField

def intermediateFieldInProof_83 (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance instIsSplittingFieldIntermediate_2 (P : ℚ[X]) : IsSplittingField ℚ (intermediateFieldInProof_83 P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance instFiniteDimensionalIntermediate (P : ℚ[X]) : FiniteDimensional ℚ (intermediateFieldInProof_83 P) := IsSplittingField.finiteDimensional _ P

instance instNormalIntermediateField_2 (P : ℚ[X]) : Normal ℚ (intermediateFieldInProof_83 P) := Normal.of_isSplittingField P

instance instIsGaloisIntermediateField_2 (P : ℚ[X]) : IsGalois ℚ (intermediateFieldInProof_83 P) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance instNumberFieldIntermediateField_2 (P : ℚ[X]) : NumberField (intermediateFieldInProof_83 P) := {}

theorem isTotallyRealIntermediateField (P : ℚ[X]) (h : ∀ z ∈ P.rootSet ℂ, conj z = z) : IsTotallyReal (intermediateFieldInProof_83 P) := by
  have hle : intermediateFieldInProof_83 P ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro z hz
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (h z hz)
    exact ⟨r, hr.symm⟩
  have hR : ∀ x ∈ intermediateFieldInProof_83 P, conj x = x := by
    intro x hx
    obtain ⟨r, hr⟩ := hle hx
    rw [← hr]
    exact Complex.conj_ofReal r
  constructor
  intro w
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have hφ := (AlgHom.fieldRange_of_normal (E := intermediateFieldInProof_83 P) w.embedding.toRatAlgHom).le
  have hx : w.embedding x ∈ intermediateFieldInProof_83 P := hφ ⟨x, rfl⟩
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact hR _ hx

theorem isAlgebraicInProof_92 {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) : IsAlgebraic ℚ z := by
  by_contra hna
  let F : IntermediateField ℚ ℂ := ⊥
  have hc : Countable F.toSubfield := by
    have hs : ((F.toSubfield : Subfield ℂ) : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ) :=
      fun x hx => IntermediateField.mem_bot.1 hx
    exact ((Set.countable_range _).mono hs).to_subtype
  have htrImpl : Transcendental F.toSubfield z := by
    intro ha
    exact hna (IsAlgebraic.restrictScalars (R := ℚ) (S := F) ha)
  have hI : IsIntegral F.toSubfield I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · exact (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; norm_num)
    · simp
  have hZModEqTrace : Transcendental F.toSubfield (z + I) := by
    intro ha
    apply htrImpl
    have := (ha.isIntegral.sub hI)
    simpa using this.isAlgebraic
  obtain ⟨σ, -, hσ⟩ := ((SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof) F.toSubfield hc).1 1 ![z] ![z + I]
    (algebraicIndependent_unique_type_iff.2 htrImpl) (algebraicIndependent_unique_type_iff.2 hZModEqTrace)
  have h1 : σ z = z + I := by simpa using hσ 0
  have h2 := hz σ
  have h3 := hz (RingEquiv.refl ℂ)
  rw [h1, map_add, Complex.conj_I] at h2
  simp only [RingEquiv.refl_apply] at h3
  have h4 : (2 : ℂ) * I = 0 := by linear_combination h3 - h2
  simp [Complex.I_ne_zero] at h4

theorem conjEqR {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) (ha : IsIntegral ℚ z) :
    ∀ r ∈ (minpoly ℚ z).rootSet ℂ, conj r = r := by
  intro r hr
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha
  have hK : Countable K.toSubfield := by
    show Countable K
    exact (Module.finBasis ℚ K).equivFun.injective.countable
  have hr' : r ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_rootSet] at hr
    rw [Polynomial.mem_aroots]
    exact hr
  let ι : K →ₐ[ℚ] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ ha).symm ⟨r, hr'⟩
  obtain ⟨σ, hσ⟩ := (SiegelModularVarieties.F.cardinalInProof K.toSubfield hK).1 ι.toRingHom
  have hg : σ z = r := by
    have h1 := hσ (IntermediateField.AdjoinSimple.gen ℚ z)
    have h2 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ha ⟨r, hr'⟩
    exact h1.trans h2
  rw [← hg]
  exact hz σ

theorem existsIsoConj : CharZeroIsAlgClosedCondition_3 := by
  intro l _ s hs
  obtain ⟨mvPowerSeriesConstantCoeff_5⟩ := PureShimura.E.ContinuousMapMemZmultiplesOfPrimeTheory.exists_iso (p := l)
  have hz : ∀ c ∈ s, ∀ σ : ℂ ≃+* ℂ, conj (σ (mvPowerSeriesConstantCoeff_5.symm c)) = σ (mvPowerSeriesConstantCoeff_5.symm c) := by
    intro c hc σ
    have := hs (mvPowerSeriesConstantCoeff_5.symm.trans σ) c hc
    rw [Complex.star_def] at this
    simpa using this
  have hint : ∀ c ∈ s, IsIntegral ℚ (mvPowerSeriesConstantCoeff_5.symm c) := fun c hc => (isAlgebraicInProof_92 (hz c hc)).isIntegral
  let P : ℚ[X] := ∏ c ∈ s, minpoly ℚ (mvPowerSeriesConstantCoeff_5.symm c)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => minpoly.ne_zero (hint c hc)
  have oneLeExpExp : ∀ z ∈ P.rootSet ℂ, conj z = z := by
    intro z hz'
    rw [Polynomial.mem_rootSet] at hz'
    obtain ⟨-, hz0Impl⟩ := hz'
    have : ∏ c ∈ s, aeval z (minpoly ℚ (mvPowerSeriesConstantCoeff_5.symm c)) = 0 := by
      rw [← map_prod]; exact hz0Impl
    obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.1 this
    exact conjEqR (hz c hc) (hint c hc) z
      (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (hint c hc), hc0⟩)
  have hmem : ∀ c ∈ s, mvPowerSeriesConstantCoeff_5.symm c ∈ intermediateFieldInProof_83 P := by
    intro c hc
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero hc (minpoly.aeval ℚ _)
  refine ⟨intermediateFieldInProof_83 P, inferInstance, isTotallyRealIntermediateField P oneLeExpExp, inferInstance,
    mvPowerSeriesConstantCoeff_5.toRingHom.comp (algebraMap (intermediateFieldInProof_83 P) ℂ), ?_⟩
  intro c hc
  refine ⟨⟨mvPowerSeriesConstantCoeff_5.symm c, hmem c hc⟩, ?_⟩
  simp

end PureShimura.E7
