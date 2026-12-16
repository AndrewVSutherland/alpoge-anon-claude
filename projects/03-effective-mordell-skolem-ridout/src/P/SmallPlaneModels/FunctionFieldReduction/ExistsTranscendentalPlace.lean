module
public import P.SmallPlaneModels.ChartEquations.SpecCommRingCatCondition
public import P.SmallPlaneModels.FunctionFieldReduction.AlgebraMapEqOne2
public import P.SmallPlaneModels.FunctionFieldReduction.MemSectionsIsSeparating
public import P.SmallPlaneModels.FunctionFieldReduction.AevalAevalIdentity

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

theorem BaseRedAlgebraMapOnFunData.placeIntermediateField {g d c : ℕ} {X : BaseRedAlgebraMapOnFunData g d} (hX : X.AsIdealCondition_2 c)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : ArithmeticCondition_17 (X.place l hl).intermediateFieldInProof_24 c := by
  intro i hi hic h0
  have hvalImpl : ∀ a : X.F, a ≠ 0 → l.valuation X.F a = 1 → (X.place l hl).reduction.valuationValueGroup (algebraMap X.F X.L a) = 1 := by
    intro a ha hvImpl
    have hmem : algebraMap X.F X.L a ∈ (X.place l hl).reduction.W := ((X.place l hl).liesOver a).2 hvImpl.le
    have hinv : algebraMap X.F X.L a⁻¹ ∈ (X.place l hl).reduction.W :=
      ((X.place l hl).liesOver a⁻¹).2 (by rw [map_inv₀, hvImpl, inv_one])
    have hu : IsUnit (⟨algebraMap X.F X.L a, hmem⟩ : (X.place l hl).reduction.W) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp; exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 ha))⟩
    exact ((X.place l hl).reduction.W.valuation_eq_one_iff _).1 hu
  have hvImpl : l.valuation X.F (i : X.F) = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := X.F) (v := l)).2 (hX l hl i hi hic)
    simpa using this
  have h1 := hvalImpl (i : X.F) (Nat.cast_ne_zero.2 hi.ne') hvImpl
  rw [map_natCast, ← NumberFieldFinrankCondition.isLocalRingIff] at h1
  apply h1
  have hn : (X.place l hl).reduction.existsPresheafStalk (i : X.L) = i := by
    have h := (X.place l hl).reduction.zModIdentity_43 (i : (X.place l hl).reduction.W)
    rw [map_natCast] at h
    simpa using h
  rw [hn, ← map_natCast (algebraMap (X.place l hl).intermediateFieldInProof_24 (X.place l hl).carrierInProof_9), h0, map_zero]

theorem BaseRedAlgebraMapOnFunData.existsTranscendentalPlace {g d : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {J : ℝ}
    {e : Fin (corollariesLogCotangent g d) → X.K} (he : X.SubmoduleReductionData J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
    {la : TendstoFinsetSumCondition g d} {MatrixAevalIffCondition : (X.place l hl).intermediateFieldInProof_24[X][Y]}
    (hG : CoeffConditionNatDegreeMvData (((4 : ℕ) : ℤ) • supportValuationSubring (X.place l hl).intermediateFieldInProof_24
      ((X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (X.place l hl).coord)))
      (arithmeticInProof_11 (fun a => (X.place l hl).reduction.existsPresheafStalk
        (algebraMap X.K X.L (e a / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4))) la) MatrixAevalIffCondition) :
    ∃ G, X.AlgebraMapMapRingHomCondition e la G := by
  classical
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
  have hBijectiveKerIdentity_2 : ∀ i, arithmeticInProof_11 e la i ∈ X.bijectiveKer 4 := fun i => by
    simp only [arithmeticInProof_11, arithmeticInProof_28]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (hsecImpl a) _
  set s : Fin 3 → X.K := fun i => arithmeticInProof_11 e la i / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4 with hs
  have hAlgebraMapIdentity_45 : ∀ i, algebraMap X.K X.L (s i) =
      arithmeticInProof_28 (fun a => algebraMap X.K X.L (e a / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4)) (la i) := fun i => by
    simp only [hs, arithmeticInProof_11, arithmeticInProof_28, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have hsWImpl : ∀ i, algebraMap X.K X.L (s i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [hAlgebraMapIdentity_45]; exact (NumberFieldFinrankCondition.mapNatCastMulMemMem heW _).1
  have hsL : ∀ i, algebraMap X.K X.L (s i) ∈
      pImpl (((4 : ℕ) : ℤ) • supportValuationSubring X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (X.place l hl).coord)) := fun i =>
    (NumberFieldFinrankCondition.powIff_7 (k := X.existsCharZeroIsAlgClosed_2) (L := X.L) hx
      (NumberFieldFinrankCondition.DependentCondition.transcendentalInProof_11 X.F hz) (n := 4)).2 (hBijectiveKerIdentity_2 i)
  have hres : (fun i => (X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (s i))) =
      arithmeticInProof_11 (fun a => (X.place l hl).reduction.existsPresheafStalk
        (algebraMap X.K X.L (e a / derivationRatFunc X.F X.x (X.place l hl).coord ^ 4))) la := funext fun i => by
    rw [hAlgebraMapIdentity_45, (NumberFieldFinrankCondition.mapNatCastMulMemMem heW _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • supportValuationSubring X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • supportValuationSubring (X.place l hl).intermediateFieldInProof_24
        ((X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, hspImpl.cardFactorialEqMapDomain hgood hz]
  have hc : CoeffConditionNatDegreeMvData ((((4 : ℕ) : ℤ) • supportValuationSubring X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (s i))) MatrixAevalIffCondition := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, -⟩ := hspImpl.algebraMapEqOne_5 X.F hsL hsWImpl hc
  have hxs := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L hx
  have hw : algebraMap X.K X.L (derivationRatFunc X.F X.x (X.place l hl).coord) ≠ 0 :=
    (_root_.map_ne_zero _).2 hD
  obtain ⟨hm, -, -⟩ := hG₀.zXCondition (pow_ne_zero 4 hw)
  have hdivImpl : ((4 : ℕ) : ℤ) • supportValuationSubring X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (X.place l hl).coord) -
      natDegreeBound X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (derivationRatFunc X.F X.x (X.place l hl).coord) ^ 4) = X.singleEqMul_2 := by
    rw [BaseRedAlgebraMapOnFunData.singleEqMul_2, addIdentity_43 hxs hz.isSeparating, ← algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L hx,
      ← zpow_natCast, powIdentity_28]
    simp only [smul_add, Nat.cast_ofNat]
    abel
  have hfunImpl : (fun j => algebraMap X.K X.L (s j) * algebraMap X.K X.L (derivationRatFunc X.F X.x (X.place l hl).coord) ^ 4) =
      arithmeticInProof_11 (fun a => algebraMap X.K X.L (e a)) la := funext fun j => by
    rw [← BaseRedAlgebraMapOnFunData.algebraMapIdentity_267, hs, ← map_pow (algebraMap X.K X.L), ← map_mul (algebraMap X.K X.L),
      div_mul_cancel₀ _ (pow_ne_zero 4 hD)]
  rw [hdivImpl, hfunImpl] at hm
  obtain ⟨G, -, hG'⟩ := BaseRedAlgebraMapOnFunData.mapRingHomIdentity_12 hm
  exact ⟨G, hG'⟩

end Arithmetic.CurveReduction
