module
public import P.BombieriLangHeights.GeneralTypeModels.IdealCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open Polynomial

private noncomputable def ratFunc_74 : (RatFunc ℚ)[X] := X ^ 2 - C (RatFunc.X ^ 5 + 1)

private lemma ratFuncIdentity_8 : ratFunc_74.natDegree = 2 := by
  unfold ratFunc_74; compute_degree!

private lemma ratFuncMonic : ratFunc_74.Monic := by
  unfold ratFunc_74; monicity!

private lemma powNeRatFunc (r : RatFunc ℚ) : r ^ 2 ≠ RatFunc.X ^ 5 + 1 := by
  intro h
  have h5 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 5 + 1) := by
    simp [RatFunc.algebraMap_X]
  have hd : (RatFunc.X ^ 5 + 1 : RatFunc ℚ).intDegree = 5 := by
    rw [h5, RatFunc.intDegree_polynomial]
    norm_num [natDegree_X_pow_add_C]
  have hNeInProof : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd
  have hr : r ≠ 0 := by rintro rfl; exact hNeInProof (by simpa using h.symm)
  rw [← h, pow_two, RatFunc.intDegree_mul hr hr] at hd
  omega

private lemma irreducibleRatFunc : Irreducible ratFunc_74 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [ratFuncIdentity_8])
    (by rw [ratFuncIdentity_8]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots ratFuncMonic.ne_zero, IsRoot, ratFunc_74] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
  exact powNeRatFunc r (sub_eq_zero.mp hr)

private theorem irreducibleRatFunc_3 : Fact (Irreducible ratFunc_74) :=
  ⟨irreducibleRatFunc⟩

attribute [local instance] irreducibleRatFunc_3

private abbrev IdealMvPolynomialCondition_26 : Type := AdjoinRoot ratFunc_74

private theorem charZeroInProof_5 : CharZero IdealMvPolynomialCondition_26 :=
  charZero_of_injective_algebraMap (algebraMap ℚ IdealMvPolynomialCondition_26).injective

attribute [local instance] charZeroInProof_5

private noncomputable def algebraMapRatFunc : IdealMvPolynomialCondition_26 := algebraMap (RatFunc ℚ) IdealMvPolynomialCondition_26 RatFunc.X

private noncomputable def adjoinRootRoot : IdealMvPolynomialCondition_26 := AdjoinRoot.root ratFunc_74

private lemma subfieldEqPow : adjoinRootRoot ^ 2 = algebraMapRatFunc ^ 5 + 1 := by
  have h : AdjoinRoot.mk ratFunc_74 (X ^ 2 - C (RatFunc.X ^ 5 + 1)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_add, map_one] at h
  rw [adjoinRootRoot, algebraMapRatFunc, AdjoinRoot.algebraMap_eq]
  linear_combination h

private theorem isAlgebraicRatFunc : Algebra.IsAlgebraic ℚ[X] (RatFunc ℚ) :=
  IsLocalization.isAlgebraic (RatFunc ℚ) (nonZeroDivisors ℚ[X])

attribute [local instance] isAlgebraicRatFunc

private theorem ratFunc_82 : Module.Finite (RatFunc ℚ) IdealMvPolynomialCondition_26 :=
  (AdjoinRoot.powerBasis irreducibleRatFunc.ne_zero).finite

attribute [local instance] ratFunc_82

private theorem isAlgebraicInProof_76 : Algebra.IsAlgebraic ℚ[X] IdealMvPolynomialCondition_26 :=
  Algebra.IsAlgebraic.trans ℚ[X] (RatFunc ℚ) IdealMvPolynomialCondition_26

attribute [local instance] isAlgebraicInProof_76

private theorem faithfulSMulInProof_2 : FaithfulSMul ℚ[X] IdealMvPolynomialCondition_26 := by
  rw [faithfulSMul_iff_algebraMap_injective,
    IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) IdealMvPolynomialCondition_26]
  exact (algebraMap (RatFunc ℚ) IdealMvPolynomialCondition_26).injective.comp
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

attribute [local instance] faithfulSMulInProof_2

private lemma algebraMapIdentity_632 : algebraMapRatFunc = algebraMap ℚ[X] IdealMvPolynomialCondition_26 X := by
  rw [algebraMapRatFunc, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) IdealMvPolynomialCondition_26, RatFunc.algebraMap_X]

private lemma isTranscendenceBasisGt_2 : IsTranscendenceBasis ℚ fun _ : Fin 1 => algebraMapRatFunc := by
  have h := (IsTranscendenceBasis.polynomial (Fin 1) ℚ).algebraMap_comp (A := IdealMvPolynomialCondition_26)
  convert h using 1
  funext i
  simp [algebraMapIdentity_632]

private lemma transcendentalInProof_18 : Transcendental ℚ algebraMapRatFunc :=
  (algebraicIndependent_unique_type_iff.mp isTranscendenceBasisGt_2.1 :)

private theorem formallyEtaleInProof : Algebra.FormallyEtale ℚ[X] IdealMvPolynomialCondition_26 :=
  have : Algebra.FormallyEtale ℚ[X] (RatFunc ℚ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ[X])
  have : Algebra.FormallyEtale (RatFunc ℚ) IdealMvPolynomialCondition_26 :=
    Algebra.FormallyEtale.of_isSeparable _ _
  Algebra.FormallyEtale.comp ℚ[X] (RatFunc ℚ) IdealMvPolynomialCondition_26

attribute [local instance] formallyEtaleInProof

private noncomputable def derivationRatFunc : Ω[IdealMvPolynomialCondition_26⁄ℚ] →ₗ[IdealMvPolynomialCondition_26] IdealMvPolynomialCondition_26 :=
  LinearMap.liftBaseChange IdealMvPolynomialCondition_26
      ((Algebra.linearMap ℚ[X] IdealMvPolynomialCondition_26) ∘ₗ
        (Polynomial.derivative' (R := ℚ)).liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ ℚ[X] IdealMvPolynomialCondition_26).symm.toLinearMap

private lemma kaehlerDifferentialEqOne : derivationRatFunc (KaehlerDifferential.D ℚ IdealMvPolynomialCondition_26 algebraMapRatFunc) = 1 := by
  rw [derivationRatFunc, LinearMap.comp_apply, LinearEquiv.coe_coe, algebraMapIdentity_632,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp


private noncomputable abbrev addSubmonoidInProof_2 (z : IdealMvPolynomialCondition_26) : Ω[IdealMvPolynomialCondition_26⁄ℚ] :=
  KaehlerDifferential.D ℚ IdealMvPolynomialCondition_26 z

private noncomputable def pluriForm (z : IdealMvPolynomialCondition_26) : PluriForm ℚ IdealMvPolynomialCondition_26 1 1 :=
  PiTensorProduct.tprod IdealMvPolynomialCondition_26 fun _ => wedgeD ℚ 1 fun _ => z

private lemma mapSmulUnivGt {M N : Type} [AddCommGroup M] [Module IdealMvPolynomialCondition_26 M]
    [AddCommGroup N] [Module IdealMvPolynomialCondition_26 N] (f : MultilinearMap IdealMvPolynomialCondition_26 (fun _ : Fin 1 => M) N)
    (a : IdealMvPolynomialCondition_26) (v : M) : f (fun _ => a • v) = a • f fun _ => v := by
  simpa using f.map_smul_univ (fun _ => a) fun _ => v

private lemma pluriFormIdentity {a b z₁ z₂ : IdealMvPolynomialCondition_26} (h : a • addSubmonoidInProof_2 z₁ = b • addSubmonoidInProof_2 z₂) :
    a • pluriForm z₁ = b • pluriForm z₂ := by
  have key : ∀ (c : IdealMvPolynomialCondition_26) (z : IdealMvPolynomialCondition_26), c • pluriForm z =
      PiTensorProduct.tprod IdealMvPolynomialCondition_26 fun _ : Fin 1 =>
        exteriorPower.ιMulti IdealMvPolynomialCondition_26 1 fun _ : Fin 1 => c • addSubmonoidInProof_2 z := by
    intro c z
    have e1 := mapSmulUnivGt
      (exteriorPower.ιMulti IdealMvPolynomialCondition_26 1 (M := Ω[IdealMvPolynomialCondition_26⁄ℚ])).toMultilinearMap c (addSubmonoidInProof_2 z)
    rw [AlternatingMap.coe_multilinearMap] at e1
    rw [e1, mapSmulUnivGt (PiTensorProduct.tprod IdealMvPolynomialCondition_26)]
    rfl
  rw [key, key, h]

private noncomputable def pluriForm_3 : PluriForm ℚ IdealMvPolynomialCondition_26 1 1 →ₗ[IdealMvPolynomialCondition_26] IdealMvPolynomialCondition_26 :=
  derivationRatFunc ∘ₗ exteriorPower.alternatingMapLinearEquiv
      (AlternatingMap.ofSubsingleton IdealMvPolynomialCondition_26 Ω[IdealMvPolynomialCondition_26⁄ℚ] Ω[IdealMvPolynomialCondition_26⁄ℚ] (0 : Fin 1)
        LinearMap.id) ∘ₗ
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

private lemma pluriFormEqAddSubmonoid (z : IdealMvPolynomialCondition_26) : pluriForm_3 (pluriForm z) = derivationRatFunc (addSubmonoidInProof_2 z) := by
  simp [pluriForm_3, pluriForm, wedgeD, PiTensorProduct.subsingletonEquiv_apply_tprod,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma aevalNeZero_48 {p : ℚ[X]} (hp : p ≠ 0) : aeval algebraMapRatFunc p ≠ 0 :=
  fun h => transcendentalInProof_18 ⟨p, hp, h⟩

private lemma valueNeZero_548 : algebraMapRatFunc ≠ 0 := by
  simpa using aevalNeZero_48 (X_ne_zero (R := ℚ))

private lemma valueNeZero_405 : adjoinRootRoot ≠ 0 := by
  intro h
  have h' := subfieldEqPow
  rw [h] at h'
  exact aevalNeZero_48 (X_pow_add_C_ne_zero (by norm_num : 0 < 5) (1 : ℚ))
    (by simp; linear_combination -h')

private lemma powNeZero_30 : adjoinRootRoot ^ 2 - 5 ≠ 0 := by
  intro h
  exact aevalNeZero_48 (X_pow_sub_C_ne_zero (by norm_num : 0 < 5) (4 : ℚ))
    (by simp; linear_combination h - subfieldEqPow)

private lemma addSubmonoidIdentity_7 : (2 * adjoinRootRoot) • addSubmonoidInProof_2 adjoinRootRoot = (5 * algebraMapRatFunc ^ 4) • addSubmonoidInProof_2 algebraMapRatFunc := by
  have h := congrArg (KaehlerDifferential.D ℚ IdealMvPolynomialCondition_26) subfieldEqPow
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, add_zero] at h
  simpa [mul_smul, ← Nat.cast_smul_eq_nsmul IdealMvPolynomialCondition_26] using h

private lemma addSubmonoidIdentity_5 : addSubmonoidInProof_2 adjoinRootRoot = (5 * algebraMapRatFunc ^ 4 / (2 * adjoinRootRoot)) • addSubmonoidInProof_2 algebraMapRatFunc := by
  have h2 : (2 * adjoinRootRoot) ≠ 0 := mul_ne_zero two_ne_zero valueNeZero_405
  calc addSubmonoidInProof_2 adjoinRootRoot = (2 * adjoinRootRoot)⁻¹ • ((2 * adjoinRootRoot) • addSubmonoidInProof_2 adjoinRootRoot) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = _ := by rw [addSubmonoidIdentity_7, smul_smul, div_eq_mul_inv,                             mul_comm]

private noncomputable def arithmeticSchemeSetting : IdealMvPolynomialCondition_26 := algebraMapRatFunc ^ 2 * adjoinRootRoot⁻¹

private lemma addSubmonoidIdentity_3 : addSubmonoidInProof_2 arithmeticSchemeSetting = (algebraMapRatFunc * (4 - algebraMapRatFunc ^ 5) / (2 * adjoinRootRoot ^ 3)) • addSubmonoidInProof_2 algebraMapRatFunc := by
  have intermediateFieldAdjoin_54 : arithmeticSchemeSetting * adjoinRootRoot = algebraMapRatFunc ^ 2 := by rw [arithmeticSchemeSetting, mul_assoc, inv_mul_cancel₀ valueNeZero_405, mul_one]
  have h := congrArg (KaehlerDifferential.D ℚ IdealMvPolynomialCondition_26) intermediateFieldAdjoin_54
  rw [Derivation.leibniz, Derivation.leibniz_pow] at h
  calc addSubmonoidInProof_2 arithmeticSchemeSetting = adjoinRootRoot⁻¹ • (adjoinRootRoot • addSubmonoidInProof_2 arithmeticSchemeSetting) := by rw [smul_smul, inv_mul_cancel₀ valueNeZero_405, one_smul]
    _ = adjoinRootRoot⁻¹ • ((2 * algebraMapRatFunc) • addSubmonoidInProof_2 algebraMapRatFunc - arithmeticSchemeSetting • addSubmonoidInProof_2 adjoinRootRoot) := by
        congr 1
        rw [eq_sub_iff_add_eq, add_comm, h]
        norm_num [mul_smul, ← Nat.cast_smul_eq_nsmul                    IdealMvPolynomialCondition_26]
    _ = _ := by
        rw [addSubmonoidIdentity_5, smul_smul, ← sub_smul, smul_smul]
        congr 1
        rw [arithmeticSchemeSetting]
        field_simp [valueNeZero_405]
        linear_combination (4 * algebraMapRatFunc) * subfieldEqPow

private noncomputable def pluriForm_2 : Fin 2 → PluriForm ℚ IdealMvPolynomialCondition_26 1 1 :=
  ![adjoinRootRoot⁻¹ • pluriForm algebraMapRatFunc, (algebraMapRatFunc * adjoinRootRoot⁻¹) • pluriForm algebraMapRatFunc]

private lemma isRegularOn_3 {S : Set IdealMvPolynomialCondition_26} {ω : PluriForm ℚ IdealMvPolynomialCondition_26 1 1}
    (c z : IdealMvPolynomialCondition_26) (hc : c ∈ S) (hz : z ∈ S) (h : ω = c • pluriForm z) :
    IsRegularOn ℚ 1 1 S ω :=
  ⟨1, fun _ => c, fun _ _ _ => z, fun _ => hc, fun _ _ _ => hz, by rw [h, Fin.sum_univ_one]; rfl⟩

private lemma isRegularOnPluriForm_4 (S : Subalgebra ℚ IdealMvPolynomialCondition_26) (hx : algebraMapRatFunc ∈ S) (hvImpl : adjoinRootRoot⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn ℚ 1 1 (S : Set IdealMvPolynomialCondition_26) (pluriForm_2 i) := by
  fin_cases i
  · exact isRegularOn_3 _ _ hvImpl hx rfl
  · exact isRegularOn_3 _ _ (S.mul_mem hx hvImpl) hx rfl

private lemma isRegularOnPluriForm_3 (S : Subalgebra ℚ IdealMvPolynomialCondition_26) (hy : adjoinRootRoot ∈ S) (hu : algebraMapRatFunc⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn ℚ 1 1 (S : Set IdealMvPolynomialCondition_26) (pluriForm_2 i) := by
  fin_cases i
  · refine isRegularOn_3 ((2 / 5 : ℚ) • algebraMapRatFunc⁻¹ ^ 4) adjoinRootRoot (S.smul_mem (pow_mem hu 4) _) hy ?_
    apply pluriFormIdentity
    rw [addSubmonoidIdentity_5, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [valueNeZero_548, valueNeZero_405]
  · refine isRegularOn_3 ((2 / 5 : ℚ) • algebraMapRatFunc⁻¹ ^ 3) adjoinRootRoot (S.smul_mem (pow_mem hu 3) _) hy ?_
    apply pluriFormIdentity
    rw [addSubmonoidIdentity_5, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [valueNeZero_548, valueNeZero_405]

private lemma addEqPow_56 : (1 + -adjoinRootRoot⁻¹ * adjoinRootRoot⁻¹ : IdealMvPolynomialCondition_26) = (adjoinRootRoot ^ 2 - 1) / adjoinRootRoot ^ 2 := by
  field_simp [valueNeZero_405]
  ring

private lemma addEqPow_24 :
    (1 + ((-5 : ℚ) • adjoinRootRoot⁻¹) * adjoinRootRoot⁻¹ : IdealMvPolynomialCondition_26) = (adjoinRootRoot ^ 2 - 5) / adjoinRootRoot ^ 2 := by
  rw [Algebra.smul_def]
  simp only [map_neg, map_ofNat]
  field_simp [valueNeZero_405]
  ring

private lemma powNeZero_28 : adjoinRootRoot ^ 2 - 1 ≠ 0 := by
  rw [subfieldEqPow, add_sub_cancel_right]
  exact pow_ne_zero _ valueNeZero_548

private lemma isRegularOnPluriForm (S : Subalgebra ℚ IdealMvPolynomialCondition_26) (ht : arithmeticSchemeSetting ∈ S)
    (ha : (1 + -adjoinRootRoot⁻¹ * adjoinRootRoot⁻¹)⁻¹ ∈ S) (hb : (1 + ((-5 : ℚ) • adjoinRootRoot⁻¹) * adjoinRootRoot⁻¹)⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn ℚ 1 1 (S : Set IdealMvPolynomialCondition_26) (pluriForm_2 i) := by
  fin_cases i
  · refine isRegularOn_3
      ((-2 : ℚ) • (arithmeticSchemeSetting ^ 2 * (1 + -adjoinRootRoot⁻¹ * adjoinRootRoot⁻¹)⁻¹ * (1 + ((-5 : ℚ) • adjoinRootRoot⁻¹) * adjoinRootRoot⁻¹)⁻¹)) arithmeticSchemeSetting
      (S.smul_mem (S.mul_mem (S.mul_mem (pow_mem ht 2) ha) hb) _) ht ?_
    apply pluriFormIdentity
    rw [addSubmonoidIdentity_3, smul_smul]
    congr 1
    rw [addEqPow_56, addEqPow_24, inv_div, inv_div, Algebra.smul_def, arithmeticSchemeSetting]
    simp only [map_neg, map_ofNat]
    field_simp [valueNeZero_548, valueNeZero_405, powNeZero_28, powNeZero_30]
    linear_combination (adjoinRootRoot ^ 2 + algebraMapRatFunc ^ 5 - 5) * subfieldEqPow
  · refine isRegularOn_3 ((-2 : ℚ) • (1 + ((-5 : ℚ) • adjoinRootRoot⁻¹) * adjoinRootRoot⁻¹)⁻¹) arithmeticSchemeSetting
      (S.smul_mem hb _) ht ?_
    apply pluriFormIdentity
    rw [addSubmonoidIdentity_3, smul_smul]
    congr 1
    rw [addEqPow_24, inv_div, Algebra.smul_def]
    simp only [map_neg, map_ofNat]
    field_simp [valueNeZero_548, valueNeZero_405, powNeZero_30]
    linear_combination subfieldEqPow

private lemma isRegularOnPluriForm_2 (S : Subalgebra ℚ IdealMvPolynomialCondition_26)
    (hloc : ∀ a ∈ S, a⁻¹ ∈ S ∨ ∀ c ∈ S, (1 + c * a)⁻¹ ∈ S) (hx : algebraMapRatFunc ∈ S) (hy : adjoinRootRoot ∈ S)
    (i : Fin 2) : IsRegularOn ℚ 1 1 (S : Set IdealMvPolynomialCondition_26) (pluriForm_2 i) := by
  rcases hloc adjoinRootRoot hy with h | h
  · exact isRegularOnPluriForm_4 S hx h i
  · refine isRegularOnPluriForm_3 S hy ?_ i
    have e : algebraMapRatFunc⁻¹ = -algebraMapRatFunc ^ 4 * (1 + -adjoinRootRoot * adjoinRootRoot)⁻¹ := by
      rw [show (1 + -adjoinRootRoot * adjoinRootRoot) = -algebraMapRatFunc ^ 5 by linear_combination -subfieldEqPow]
      field_simp [valueNeZero_548]
    rw [e]
    exact S.mul_mem (S.neg_mem (pow_mem hx 4)) (h _ (S.neg_mem hy))

section LocalRing

variable {K : Type} [Field K] [Algebra ℚ K] (Y : Model ℚ K)

private def subalgebraInProof_128 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chartImpl b)) :
    Subalgebra ℚ K where
  carrier := Y.localRingImpl b q
  mul_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.chartImpl b).mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.chartImpl b).add_mem ((Y.chartImpl b).mul_mem s₂.2 h₁) ((Y.chartImpl b).mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' := by
    intro r
    refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    simpa using (Y.chartImpl b).algebraMap_mem r

private lemma zMemSubalgebra {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.chartImpl b)} {z : K} (hz : z ∈ Y.chartImpl b) : z ∈ subalgebraInProof_128 Y b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hz⟩

private lemma subalgebraMembership_30 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chartImpl b))
    (i : Fin (Y.M + 1)) :
    Y.x i / Y.x b ∈ subalgebraInProof_128 Y b q :=
  zMemSubalgebra Y (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma subalgebraMembership_31 {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chartImpl b)} {a : K}
    (ha : a ∈ subalgebraInProof_128 Y b q) : a⁻¹ ∈ subalgebraInProof_128 Y b q ∨
      ∀ c ∈ subalgebraInProof_128 Y b q, (1 + c * a)⁻¹ ∈ subalgebraInProof_128 Y b q := by
  obtain ⟨s, hs, hsa⟩ := ha
  by_cases hα : (⟨_, hsa⟩ : Y.chartImpl b) ∈ q.asIdeal
  · right
    rintro c ⟨s', hs', hscImpl⟩
    by_cases h0 : 1 + c * a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨s * s' + ⟨_, hscImpl⟩ * ⟨_, hsa⟩, fun h => ?_, ?_⟩
    · have := q.asIdeal.sub_mem h (q.asIdeal.mul_mem_left ⟨_, hscImpl⟩ hα)
      rw [add_sub_cancel_right] at this
      exact (q.isPrime.mem_or_mem this).elim hs hs'
    · show ((s : K) * s' + (s' * c) * (s * a)) * (1 + c * a)⁻¹ ∈ Y.chartImpl b
      rw [show ((s : K) * s' + (s' * c) * (s * a)) = s * s' * (1 + c * a) by ring, mul_assoc,
        mul_inv_cancel₀ h0, mul_one]
      exact (Y.chartImpl b).mul_mem s.2 s'.2
  · left
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨⟨_, hsa⟩, hα, ?_⟩
    show (s : K) * a * a⁻¹ ∈ Y.chartImpl b
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    exact s.2

end LocalRing

private lemma algebraMapMemE (E : IntermediateField ℚ IdealMvPolynomialCondition_26) (hx : algebraMapRatFunc ∈ E)
    (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) IdealMvPolynomialCondition_26 r ∈ E := by
  have aevalEqEvalEval : ∀ p : ℚ[X],
      algebraMap (RatFunc ℚ) IdealMvPolynomialCondition_26 (algebraMap ℚ[X] (RatFunc ℚ) p) ∈ E := by
    intro p
    rw [← IsScalarTower.algebraMap_apply]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ ℚ[X] IdealMvPolynomialCondition_26]
      exact E.algebraMap_mem a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a _ =>
      rw [map_mul, map_pow, ← algebraMapIdentity_632, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ ℚ[X] IdealMvPolynomialCondition_26]
      exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact E.div_mem (aevalEqEvalEval _) (aevalEqEvalEval _)

private lemma intermediateFieldEqTop_9 :
    IntermediateField.adjoin ℚ (Set.range ![(1 : IdealMvPolynomialCondition_26), algebraMapRatFunc, algebraMapRatFunc ^ 2, adjoinRootRoot]) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range ![(1 : IdealMvPolynomialCondition_26), algebraMapRatFunc, algebraMapRatFunc ^ 2, adjoinRootRoot])
  have hx : algebraMapRatFunc ∈ E := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hy : adjoinRootRoot ∈ E := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
  suffices h : ∀ z, z ∈ E from eq_top_iff.mpr fun z _ => h z
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact algebraMapMemE E hx a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      exact E.mul_mem h hy

private noncomputable def modelInProof_15 : Model ℚ IdealMvPolynomialCondition_26 where
  M := 3
  x := ![1, algebraMapRatFunc, algebraMapRatFunc ^ 2, adjoinRootRoot]
  x_zero := rfl
  x_ne := by
    intro b
    fin_cases b <;> simp [valueNeZero_548, valueNeZero_405]
  adjoin_x := intermediateFieldEqTop_9

private lemma isRegularOnModel (i : Fin 2) (b : Fin (modelInProof_15.M + 1))
    (q : PrimeSpectrum (modelInProof_15.chartImpl b)) :
    IsRegularOn ℚ 1 1 (modelInProof_15.localRingImpl b q) (pluriForm_2 i) := by
  have hloc : ∀ a ∈ subalgebraInProof_128 modelInProof_15 b q, a⁻¹ ∈ subalgebraInProof_128 modelInProof_15 b q ∨
      ∀ c ∈ subalgebraInProof_128 modelInProof_15 b q, (1 + c * a)⁻¹ ∈ subalgebraInProof_128 modelInProof_15 b q :=
    fun a ha => subalgebraMembership_31 modelInProof_15 ha
  have hg := subalgebraMembership_30 modelInProof_15 b q
  show IsRegularOn ℚ 1 1 (subalgebraInProof_128 modelInProof_15 b q : Set IdealMvPolynomialCondition_26) _
  set S := subalgebraInProof_128 modelInProof_15 b q
  fin_cases b
  · have h1 : algebraMapRatFunc / 1 ∈ S := hg 1
    have h3 : adjoinRootRoot / 1 ∈ S := hg 3
    rw [div_one] at h1 h3
    exact isRegularOnPluriForm_2 S hloc h1 h3 i
  · have h2 : algebraMapRatFunc ^ 2 / algebraMapRatFunc ∈ S := hg 2
    have h3 : adjoinRootRoot / algebraMapRatFunc ∈ S := hg 3
    have hx : algebraMapRatFunc ∈ S := by rwa [pow_two, mul_div_cancel_right₀ _ valueNeZero_548] at h2
    have hy : adjoinRootRoot ∈ S := by
      have := S.mul_mem h3 hx
      rwa [div_mul_cancel₀ _ valueNeZero_548] at this
    exact isRegularOnPluriForm_2 S hloc hx hy i
  · have h0 : 1 / algebraMapRatFunc ^ 2 ∈ S := hg 0
    have h3 : adjoinRootRoot / algebraMapRatFunc ^ 2 ∈ S := hg 3
    have hx : algebraMapRatFunc ∈ S := by
      have := S.sub_mem (pow_mem h3 2) (pow_mem h0 2)
      convert this using 1
      field_simp [valueNeZero_548]
      linear_combination -subfieldEqPow
    have hy : adjoinRootRoot ∈ S := by
      have := S.mul_mem h3 (pow_mem hx 2)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 valueNeZero_548)] at this
    exact isRegularOnPluriForm_2 S hloc hx hy i
  · have h0 : 1 / adjoinRootRoot ∈ S := hg 0
    have h1 : algebraMapRatFunc / adjoinRootRoot ∈ S := hg 1
    have h2 : algebraMapRatFunc ^ 2 / adjoinRootRoot ∈ S := hg 2
    rw [one_div] at h0
    rcases hloc _ h0 with h | h
    · rw [inv_inv] at h
      have hx : algebraMapRatFunc ∈ S := by
        have := S.mul_mem h1 h
        rwa [div_mul_cancel₀ _ valueNeZero_405] at this
      exact isRegularOnPluriForm_2 S hloc hx h i
    · refine isRegularOnPluriForm S (by rwa [arithmeticSchemeSetting, ← div_eq_mul_inv]) (h _ (S.neg_mem h0))
        (h _ (S.smul_mem h0 _)) i

public theorem modelCondition_5 : ModelCondition_7 := by
  refine ⟨IdealMvPolynomialCondition_26, inferInstance, inferInstance, modelInProof_15,
    ⟨fun _ => algebraMapRatFunc, isTranscendenceBasisGt_2⟩, 1, pluriForm_2, ⟨?_, fun _ => algebraMapRatFunc,
      isTranscendenceBasisGt_2.1, ?_⟩, fun i b q => isRegularOnModel i b q⟩
  · intro h
    have h' := congrArg pluriForm_3 h
    rw [map_zero] at h'
    change pluriForm_3 (adjoinRootRoot⁻¹ • pluriForm algebraMapRatFunc) = 0 at h'
    rw [LinearMap.map_smul, pluriFormEqAddSubmonoid, kaehlerDifferentialEqOne, smul_eq_mul, mul_one] at h'
    exact inv_ne_zero valueNeZero_405 h'
  · intro i
    fin_cases i
    show (algebraMapRatFunc * adjoinRootRoot⁻¹) • pluriForm algebraMapRatFunc = algebraMapRatFunc • adjoinRootRoot⁻¹ • pluriForm algebraMapRatFunc
    rw [smul_smul]

end Arithmetic.V.SchemeSetting
