module
public import P.SmallPlaneModels.AdmissibleFamilies.FieldIdentity
public import P.SmallPlaneModels.FunctionFieldReduction.AlgebraMapEqOne2
public import P.SmallPlaneModels.FunctionFieldReduction.MemSectionsHo

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) {J : ℝ} (he : X.SubmoduleReductionData J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)

structure InlConditionLamCondition (c : s.σ.Γ) (e' : Fin (corollariesLogCotangent s.σ.g d) → (X.place l hl).carrierInProof_9)
    (G : (X.place l hl).intermediateFieldInProof_24[X][Y]) : Prop where
  coeff_mem : ∀ j i, algebraMap X.F X.L (((C.G c).coeff j).coeff i) ∈ (X.place l hl).reduction.W
  placeReduction : ∀ j i, (X.place l hl).reduction.cardFactorial_5
    (algebraMap X.F X.existsCharZeroIsAlgClosed_2 (((C.G c).coeff j).coeff i)) = (G.coeff j).coeff i
  existsGen : (X.place l hl).reduction.OrthonormalCondition (algebraMap X.K X.L (C.toAffinePoint_4 c))
    fun j : Fin s.σ.irredInProof => algebraMap X.K X.L (C.toAffinePoint_5 c) ^ (j : ℕ)
  isPrimitive : (X.place l hl).reduction.DependentCondition (algebraMap X.K X.L (C.toAffinePoint_4 c))
  hAlgebraMapMemPlace : algebraMap X.K X.L (C.toAffinePoint_5 c) ∈ (X.place l hl).reduction.W
  hPlaceIdentity : (X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (C.toAffinePoint_4 c)) = arithmeticInProof_6 (arithmeticInProof_11 e' (la c))
  hPlaceIdentity_2 : (X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (C.toAffinePoint_5 c)) = arithmeticInProof_10 (arithmeticInProof_11 e' (la c))
  hPlaceEqOne : (X.place l hl).reduction.valuationValueGroup (algebraMap X.K X.L (C.existsIsRelPrimePderiv c)) = 1

include he

theorem distIdentity_20 (c : s.σ.Γ) {e' : Fin (corollariesLogCotangent s.σ.g d) → (X.place l hl).carrierInProof_9}
    {G : (X.place l hl).intermediateFieldInProof_24[X][Y]}
    (heImpl : ∀ a, e' a = (X.place l hl).reduction.existsPresheafStalk
      (algebraMap X.K X.L (e a / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4)))
    (hG : CoeffConditionNatDegreeMvData (((4 : ℕ) : ℤ) • supportValuationSubring (X.place l hl).intermediateFieldInProof_24
      ((X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (X.place l hl).coord))) (arithmeticInProof_11 e' (la c)) G) :
    C.InlConditionLamCondition hl c e' G := by
  classical
  obtain rfl : e' = _ := funext heImpl
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have hgood := (X.place l hl).good.hcommCells
  obtain ⟨sp, hspImpl⟩ := hgood.existsQIdentityGenusIdentity
  have hD : derivationRatFunc X.F X.x (X.place l hl).coord ≠ 0 := NumberFieldFinrankCondition.DependentCondition.valueNeZero_98 hx hz
  have hsecImpl : ∀ a, e a ∈ X.bijectiveKer 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have hELeL : ∀ a, e a ∈ X.iffLinearIndependentSubmodule l hl 4 := fun a => by
    rw [← he.hSubmoduleIdentity_2 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have heW : ∀ a, algebraMap X.K X.L (e a / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.MemSectionsMemAlgebraMapMemData X.F X.x (X.place l hl).coord 4 (e a) from hELeL a).mem
  have hBijectiveKerIdentity_2 : ∀ i, arithmeticInProof_11 e (la c) i ∈ X.bijectiveKer 4 := fun i => by
    simp only [arithmeticInProof_11, arithmeticInProof_28]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (hsecImpl a) _
  set w : Fin 3 → X.K := fun i => arithmeticInProof_11 e (la c) i / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4 with hw
  have hAlgebraMapIdentity_45 : ∀ i, algebraMap X.K X.L (w i) =
      arithmeticInProof_28 (fun a => algebraMap X.K X.L (e a / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4)) (la c i) := fun i => by
    simp only [hw, arithmeticInProof_11, arithmeticInProof_28, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have hsWImpl : ∀ i, algebraMap X.K X.L (w i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [hAlgebraMapIdentity_45]; exact (NumberFieldFinrankCondition.mapNatCastMulMemMem heW _).1
  have hsL : ∀ i, algebraMap X.K X.L (w i) ∈
      pImpl (((4 : ℕ) : ℤ) • supportValuationSubring X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (X.place l hl).coord)) := fun i => by
    have h := (NumberFieldFinrankCondition.powIff_7 (k := X.existsCharZeroIsAlgClosed_2) (L := X.L) hx
      (NumberFieldFinrankCondition.DependentCondition.transcendentalInProof_11 X.F hz) (n := 4)).2 (hBijectiveKerIdentity_2 i)
    exact h
  have hres : (fun i => (X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (w i))) =
      arithmeticInProof_11 (fun a => (X.place l hl).reduction.existsPresheafStalk
        (algebraMap X.K X.L (e a / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4))) (la c) := funext fun i => by
    rw [hAlgebraMapIdentity_45, (NumberFieldFinrankCondition.mapNatCastMulMemMem heW _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • supportValuationSubring X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • supportValuationSubring (X.place l hl).intermediateFieldInProof_24
        ((X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, hspImpl.cardFactorialEqMapDomain hgood hz]
  have hc : CoeffConditionNatDegreeMvData ((((4 : ℕ) : ℤ) • supportValuationSubring X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (w i))) G := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, hcoefImpl, hfr, hyWImpl, hprim, hvImpl⟩ := hspImpl.algebraMapEqOne_5 X.F hsL hsWImpl hc
  obtain ⟨-, -, hxr, hyr, -⟩ := hspImpl.finrankIdentity_47 hsL hsWImpl hc.toCommGroupTopologicalSpaceOpenData
  have hx1 : w 1 / w 0 = C.toAffinePoint_4 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hy1 : w 2 / w 0 = C.toAffinePoint_5 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hxL : arithmeticInProof_6 (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.toAffinePoint_4 c) := by
    rw [← hx1, map_div₀]; rfl
  have hyL : arithmeticInProof_10 (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.toAffinePoint_5 c) := by
    rw [← hy1, map_div₀]; rfl
  have hReduction := hG₀.finsuppEqAdd
  rw [hxL, hyL] at hReduction
  have hRangeIdentity_49 := (show CoeffConditionNatDegreeMvData _ _ _ from C.rangeInProof c).finsuppEqAdd
  rw [show arithmeticInProof_6 (fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la c) i)) = algebraMap X.K X.L (C.toAffinePoint_4 c) from
      (map_div₀ _ _ _).symm,
    show arithmeticInProof_10 (fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la c) i)) = algebraMap X.K X.L (C.toAffinePoint_5 c) from
      (map_div₀ _ _ _).symm] at hRangeIdentity_49
  obtain rfl : G₀ = C.G c :=
    map_injective _ (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective) (hReduction.isomorphicImpl hRangeIdentity_49)
  have hdegImpl : (C.G c).natDegree = s.σ.irredInProof := (C.rangeInProof c).natDegreeEqDegree s.σ.two_le
  rw [hdegImpl, hx1, hy1] at hfr
  rw [hx1, hy1] at hvImpl
  rw [hxL, hres] at hxr
  rw [hyL, hres] at hyr
  exact ⟨fun j i => (hcoefImpl j i).1, fun j i => (hcoefImpl j i).2, hfr, hx1 ▸ hprim, hy1 ▸ hyWImpl, hxr, hyr, hvImpl⟩

private theorem existsPlaceIntermediateField :
    ∃ (e' : Fin (corollariesLogCotangent s.σ.g d) → (X.place l hl).carrierInProof_9) (G : (X.place l hl).intermediateFieldInProof_24[X][Y]),
      C.InlConditionLamCondition hl (C.pair l).1 e' G := by
  obtain ⟨e', G, -, heImpl, hG, -, -⟩ := C.valuationBound_2 l hl
  exact ⟨e', G, C.distIdentity_20 he hl _ heImpl hG⟩

theorem fieldIdentityInl : (C.fieldIdentity (.inl (C.pair l).1)).ContinuousOnPtsCondition l
    ((X.place l hl).reduction.W.comap (algebraMap X.K X.L)) (C.toAffinePoint_5 (C.pair l).1) (C.G (C.pair l).1) := by
  obtain ⟨e', G, hr⟩ := C.existsPlaceIntermediateField he hl
  have hplImpl : TranscendentalTranscendentalMonic (C.toAffinePoint_4 (C.pair l).1) (C.toAffinePoint_5 (C.pair l).1) (C.G (C.pair l).1) :=
    (C.rangeInProof _).fieldIdentity_2
  have hdegImpl : (C.G (C.pair l).1).natDegree = s.σ.irredInProof := (C.rangeInProof _).natDegreeEqDegree s.σ.two_le
  have hfd : (C.fieldIdentity (.inl (C.pair l).1)).transcendentalEqFinrank = s.σ.irredInProof := hplImpl.natDegree_eq.symm.trans hdegImpl
  refine ⟨hplImpl, fun a ha => ?_, hr.isPrimitive.mem, hr.hAlgebraMapMemPlace, fun A hA hW j => ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver a).2 ha
  · intro i
    have hA' : A.degree < s.σ.irredInProof :=
      degree_le_natDegree.trans_lt (by exact_mod_cast hfd ▸ hA)
    exact ((X.place l hl).liesOver _).1 ((hr.existsGen.algebraMapIff_11 hA').1 hW j i)
  · rw [ValuationSubring.mem_comap, map_inv₀, NumberFieldFinrankCondition.iffValuationLeOneIff, map_inv₀]
    change ((X.place l hl).reduction.valuationValueGroup (algebraMap X.K X.L (C.existsIsRelPrimePderiv (C.pair l).1)))⁻¹ ≤ 1
    rw [hr.hPlaceEqOne, inv_one]

omit he in
private theorem aevalAevalInProof_5 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.RelIndexCondition y) (P : F[X][Y]) : η.RelIndexCondition (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact IsIntegral.add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (IsIntegral.pow hy n)
    have h : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral _ (algebraMap (Algebra.adjoin F {η.T}) K ⟨_, h⟩))

include hl in
theorem inlMemFieldIdentity :
    C.inlInr_31 (.inl (C.pair l).1) ∈ (C.fieldIdentity (.inl (C.pair l).1)).abc_and_logarithmicRadicalBound l := by
  obtain ⟨e', G, hr⟩ := C.existsPlaceIntermediateField he hl
  have hg := C.fieldIdentityInl he hl
  refine hg.abcAndLogarithmicRadicalBoundIffIs (IsIntegral.pow (aevalAevalInProof_5 (Frame.subringInclusion hg.yMemAbcAndLogarithmicRadicalBound)
    _) _) ?_
  refine pow_mem ?_ _
  rw [ValuationSubring.mem_comap, NumberFieldFinrankCondition.iffValuationLeOneIff]
  exact hr.hPlaceEqOne.le

theorem matrixCardIdentity_2 (hT : LogConditionLeafData) (k : ℕ) : (C.matrixCard hT).tailGt (X.bijectiveKer k) k l = X.iffLinearIndependentSubmodule l hl k := by
  obtain ⟨e', G, hr⟩ := C.existsPlaceIntermediateField he hl
  have hc : (C.matrixCard hT).heightOneSpectrum_8 l = {.inl (C.pair l).1} := by simp [matrixCard, hl]
  have hd := (C.functionFieldDistinct (.inl (C.pair l).1)).2
  have ha : derivationRatFunc X.F (C.toAffinePoint_4 (C.pair l).1) X.x = (derivationRatFunc X.F X.x (C.toAffinePoint_4 (C.pair l).1))⁻¹ :=
    eq_inv_of_mul_eq_one_left hd
  have hvImpl : (X.place l hl).reduction.valuationValueGroup
      (algebraMap X.K X.L (C.existsIsRelPrimePderiv (C.pair l).1 ^ (s.σ.irredInProof * k))) = 1 := by
    rw [map_pow, map_pow, hr.hPlaceEqOne, one_pow]
  ext u
  have hμ : (C.fieldIdentity (.inl (C.pair l).1)).triv k u =
      u / derivationRatFunc X.F X.x (C.toAffinePoint_4 (C.pair l).1) ^ k * C.existsIsRelPrimePderiv (C.pair l).1 ^ (s.σ.irredInProof * k) := by
    change u * (C.inlInr_31 (.inl (C.pair l).1) * derivationRatFunc X.F (C.toAffinePoint_4 (C.pair l).1) X.x) ^ k = _
    rw [ha, inlInr_31, mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    ring
  rw [FrameFrameHeightOneSpectrumTrivData.tailGtIffFrame_2 hc (C.fieldIdentityInl he hl) (C.matrixCardBijectiveKer hT k)]
  change u ∈ X.bijectiveKer k ∧ algebraMap X.K X.L ((C.fieldIdentity (.inl (C.pair l).1)).triv k u) ∈ (X.place l hl).reduction.W ↔
    (X.place l hl).reduction.MemSectionsMemAlgebraMapMemData X.F X.x (X.place l hl).coord k u
  rw [NumberFieldFinrankCondition.iffKeyAlgebraMap X.transcendental (X.place l hl).isPrimitive hr.isPrimitive, hμ, NumberFieldFinrankCondition.iffValuationLeOneIff, map_mul, map_mul, hvImpl, mul_one,
    ← NumberFieldFinrankCondition.iffValuationLeOneIff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
