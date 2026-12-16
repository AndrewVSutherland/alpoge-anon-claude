module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition2
public import P.DiophantineApplications.CurveFunctionFields.AdjoinEqRingClosureMemIntegral
public import P.DiophantineApplications.CurveFunctionFields.FiniteDimensionalCharZero
public import P.DiophantineApplications.CurveFunctionFields.IsIntegralIsIntegral
public import P.DiophantineApplications.CurveFunctionFields.Basis
public import P.DiophantineApplications.CurveFunctionFields.ToAlgebra
public import P.DiophantineApplications.CurveFunctionFields.AlgebraMapIdentity
public import P.DiophantineApplications.CurveFunctionFields.Transfer
public import P.DiophantineApplications.CurveFunctionFields.ClosedIsIntegral
public import P.DiophantineApplications.CurveFunctionFields.HderivTranscendental
public import P.DiophantineApplications.CurveFunctionFields.Matrix

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace TopologicalSpaceSpaceCondition_3

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem intermediateFieldMembership (D : Derivation k K K) {τ : K} (hD : D τ = 1) {a : K}
    (ha : a ∈ Algebra.adjoin k ({τ} : Set K)) : D a ∈ Algebra.adjoin k ({τ} : Set K) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, hD]; exact Subalgebra.one_mem _
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

theorem mvPolynomialIdentity_9 (D : Derivation k K K) {τ : K} (hD : D τ = 1) (θ : K)
    (p : (Algebra.adjoin k ({τ} : Set K))[X]) :
    ∃ r ∈ Algebra.adjoin (Algebra.adjoin k ({τ} : Set K)) ({θ} : Set K),
      D (aeval θ p) = r + aeval θ (derivative p) * D θ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r₁, hr₁, h₁⟩ := hp
    obtain ⟨r₂, hr₂, h₂⟩ := hq
    refine ⟨r₁ + r₂, Subalgebra.add_mem _ hr₁ hr₂, ?_⟩
    rw [map_add, map_add, h₁, h₂, derivative_add, map_add]
    ring
  | monomial i a =>
    have ha : D (a : K) ∈ Algebra.adjoin k ({τ} : Set K) := intermediateFieldMembership D hD a.2
    refine ⟨θ ^ i * D (a : K), Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ θ) i)
      (Subalgebra.algebraMap_mem _ (⟨D (a : K), ha⟩ : Algebra.adjoin k ({τ} : Set K))), ?_⟩
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    change (a : K) * (i * (θ ^ (i - 1) * D θ)) + θ ^ i * D (a : K) = θ ^ i * D (a : K) + (a : K) * i * θ ^ (i - 1) * D θ
    ring


theorem isIntegralDistinct_8 [CharZero k] {τ : K} (hτ : Transcendental k τ) [FiniteDimensional k⟮τ⟯ K]
    {O : ValuationSubring K} (hO : AlgebraMapCondition_8 k K O) (hnposInProof : τ ∈ O) {x : K} (hx : x ∈ O) :
    ∃ d : K, IsIntegral (Algebra.adjoin k ({τ} : Set K)) d ∧
      IsIntegral (Algebra.adjoin k ({τ} : Set K)) (x * d) ∧ d ≠ 0 ∧ d⁻¹ ∈ O := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := Algebra.adjoin k ({τ} : Set K)
  have : IsPrincipalIdealRing A := CharZeroTranscendentalCondition_6.isPrincipalIdealRingAdjoin hτ
  have : Algebra.IsSeparable k⟮τ⟯ K := Algebra.IsSeparable.of_integral _ _
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A k⟮τ⟯ K
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension (A := A) k⟮τ⟯ K
  have torsionPoints_3 : ∀ c : C, (c : K) ∈ O := fun c ↦ (CharZeroTranscendentalCondition_6.valuationSubringIffIntegralClosure τ c).2 c.2 O hO hnposInProof
  let φ : C →+* O := (algebraMap C K).codRestrict O torsionPoints_3
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hmem : ∀ c : C, c ∈ p ↔ O.valuation (c : K) < 1 := fun c ↦ O.valuation_lt_one_iff (φ c)
  have hunit : ∀ c : C, c ∉ p → (c : K) ≠ 0 ∧ (c : K)⁻¹ ∈ O := by
    intro c hc
    have hvImpl : O.valuation (c : K) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (torsionPoints_3 c)) (not_lt.1 fun h ↦ hc ((hmem c).2 h))
    refine ⟨fun h ↦ by rw [h, map_zero] at hvImpl; exact zero_ne_one hvImpl, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, hvImpl, inv_one]
  have key : ∀ c d : C, c ∉ p → x * c = d → ∃ d' : K, IsIntegral A d' ∧ IsIntegral A (x * d') ∧ d' ≠ 0 ∧
      d'⁻¹ ∈ O := fun c d hc h ↦ ⟨c, c.2, h ▸ d.2, (hunit c hc).1, (hunit c hc).2⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
  have hb0Impl : algebraMap C K b ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 (nonZeroDivisors.ne_zero hb)
  by_cases hbpImpl : b ∉ p
  · exact key b a hbpImpl (div_mul_cancel₀ _ hb0Impl)
  rw [not_not] at hbpImpl
  have hp : p ≠ ⊥ := fun h ↦ nonZeroDivisors.ne_zero hb (by rw [h] at hbpImpl; exact (Submodule.mem_bot _).1 hbpImpl)
  let subsemiringMvPolynomial := Localization.AtPrime p
  have : IsDiscreteValuationRing subsemiringMvPolynomial := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp subsemiringMvPolynomial
  have hinj : Function.Injective (algebraMap C subsemiringMvPolynomial) :=
    IsLocalization.injective subsemiringMvPolynomial p.primeCompl_le_nonZeroDivisors
  have coeffInProof_52 := (ValuationRing.iff_dvd_total (R := subsemiringMvPolynomial)).1 inferInstance
  rcases coeffInProof_52.total (algebraMap C subsemiringMvPolynomial a) (algebraMap C subsemiringMvPolynomial b) with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨c, d, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
    have hcd : b * d = a * c := hinj (by rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    have hxc : algebraMap C K a / algebraMap C K b * algebraMap C K c = algebraMap C K d := by
      rw [div_mul_eq_mul_div, div_eq_iff hb0Impl, ← map_mul, ← map_mul, ← hcd, mul_comm]
    by_cases hc : c ∈ p
    · refine absurd ((hmem d).2 ?_) d.2
      change O.valuation (algebraMap C K d) < 1
      rw [← hxc, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hx)) ((hmem c).1 hc)
    · exact key c d hc hxc
  · obtain ⟨c, d, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
    have hcd : a * d = b * c := hinj (by rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    refine key d c d.2 ?_
    rw [div_mul_eq_mul_div, div_eq_iff hb0Impl]
    change algebraMap C K a * algebraMap C K (d : C) = algebraMap C K c * algebraMap C K b
    rw [← map_mul, ← map_mul, hcd, mul_comm]

theorem aevalMemO_3 [CharZero k] {τ θ : K} (hτ : Transcendental k τ) [FiniteDimensional k⟮τ⟯ K]
    (hθ : IsIntegral (Algebra.adjoin k ({τ} : Set K)) θ)
    (hgen : IntermediateField.adjoin k⟮τ⟯ ({θ} : Set K) = ⊤) (l : Ω[K⁄k] →ₗ[K] K)
    (hl : l (KaehlerDifferential.D k K τ) = 1) {w : Ω[K⁄k]} (hw : w ∈ Corollaries.Curves.regularDifferentials k K)
    {O : ValuationSubring K} (hO : AlgebraMapCondition_8 k K O) (hnposInProof : τ ∈ O) :
    aeval θ (derivative (minpoly k⟮τ⟯ θ)) ^ 2 * l w ∈ O := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := Algebra.adjoin k ({τ} : Set K)
  have : IsPrincipalIdealRing A := CharZeroTranscendentalCondition_6.isPrincipalIdealRingAdjoin hτ
  have : Algebra.IsSeparable k⟮τ⟯ K := Algebra.IsSeparable.of_integral _ _
  let D : Derivation k K K := l.compDer (KaehlerDifferential.D k K)
  have hKaehlerDifferentialIdentity : D τ = 1 := hl
  have hDl : ∀ u, l (KaehlerDifferential.D k K u) = D u := fun u ↦ rfl
  have hg : minpoly k⟮τ⟯ θ = (minpoly A θ).map (algebraMap A k⟮τ⟯) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' k⟮τ⟯ hθ
  have hδ : aeval θ (derivative (minpoly k⟮τ⟯ θ)) = aeval θ (derivative (minpoly A θ)) := by
    rw [hg, derivative_map, aeval_map_algebraMap]
  let R := Algebra.adjoin A ({θ} : Set K)
  have hIsIntegralEqAdjoinLeIntegral : ∀ r ∈ R, IsIntegral A r := fun r hr ↦ adjoin_le_integralClosure hθ hr
  have algebraMapInProof_163 : aeval θ (derivative (minpoly A θ)) ∈ R := aeval_mem_adjoin_singleton A _
  set δ := aeval θ (derivative (minpoly A θ)) with hAddIdentity_8
  have hAddEqBy_34 : δ * D θ ∈ R := by
    obtain ⟨r, hr, h⟩ := mvPolynomialIdentity_9 D hKaehlerDifferentialIdentity θ (minpoly A θ)
    rw [minpoly.aeval, map_zero] at h
    have : δ * D θ = -r := by rw [hAddIdentity_8]; linear_combination -h
    rw [this]
    exact R.neg_mem hr
  have hRMembership : ∀ r ∈ R, δ * D r ∈ R := by
    intro r hr
    have hr₀ : r ∈ Algebra.adjoin A ({θ} : Set K) := hr
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr₀
    obtain ⟨q, rfl⟩ := hr₀
    obtain ⟨r', hr', h⟩ := mvPolynomialIdentity_9 D hKaehlerDifferentialIdentity θ q
    change δ * D (aeval θ q) ∈ R
    rw [h, mul_add, mul_left_comm]
    exact R.add_mem (R.mul_mem algebraMapInProof_163 hr') (R.mul_mem (aeval_mem_adjoin_singleton A _) hAddEqBy_34)
  have hCoeffInProof_10 : ∀ c, IsIntegral A c → δ * c ∈ R := by
    intro c hc
    have h := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.isIntegralIsIntegral_3 k⟮τ⟯ K θ hgen c
    rw [hδ] at h
    rw [h]
    refine Subalgebra.sum_mem _ fun i _ ↦ R.mul_mem ?_ (R.pow_mem (Algebra.self_mem_adjoin_singleton A θ) i)
    have hb : (minpolyDiv k⟮τ⟯ θ).coeff i ∈ R := by
      rw [← minpolyDiv_eq_of_isIntegrallyClosed k⟮τ⟯ hθ]
      exact coeff_minpolyDiv_mem_adjoin θ i
    have hint : IsIntegral A (Algebra.trace k⟮τ⟯ K (c * (minpolyDiv k⟮τ⟯ θ).coeff i)) :=
      Algebra.isIntegral_trace (hc.mul (hIsIntegralEqAdjoinLeIntegral _ hb))
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← ha, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem R a
  have hsq : ∀ c, IsIntegral A c → IsIntegral A (δ ^ 2 * D c) := by
    intro c hc
    have h1 := hRMembership _ (hCoeffInProof_10 c hc)
    have h2 := hRMembership _ algebraMapInProof_163
    have : δ ^ 2 * D c = δ * D (δ * c) - δ * D δ * c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [this]
    exact (hIsIntegralEqAdjoinLeIntegral _ h1).sub ((hIsIntegralEqAdjoinLeIntegral _ h2).mul hc)
  have hIsIntegralIdentity_13 : ∀ c, IsIntegral A c → c ∈ O := fun c hc ↦ (adjoinEqRingClosureMemIntegral k K τ c).2 hc O hO hnposInProof
  have hPowEqBy_7 : ∀ x ∈ O, δ ^ 2 * D x ∈ O := by
    intro x hx
    obtain ⟨d, hd, hxd, hd0Impl, aevalDerivative_7⟩ := isIntegralDistinct_8 hτ hO hnposInProof hx
    have : δ ^ 2 * D x = (δ ^ 2 * D (x * d) - x * (δ ^ 2 * D d)) * d⁻¹ := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
    rw [this]
    exact mul_mem (sub_mem (hIsIntegralIdentity_13 _ (hsq _ hxd)) (mul_mem hx (hIsIntegralIdentity_13 _ (hsq _ hd)))) aevalDerivative_7
  have hwO := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw O) hO
  clear hw
  rw [hδ]
  induction hwO using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hω
    rw [map_smul, smul_eq_mul, hDl, mul_left_comm]
    exact mul_mem hc (hPowEqBy_7 u hu)
  | zero => rw [map_zero, mul_zero]; exact zero_mem O
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm]
    exact mul_mem (hO a) hx

theorem aevalMemO_5 [CharZero k] {τ θ : K} (hτ : Transcendental k τ) {E : IntermediateField k K}
    (hE : k⟮τ⟯ = E) [FiniteDimensional E K] (hθ : IsIntegral (Algebra.adjoin k ({τ} : Set K)) θ)
    (hgen : IntermediateField.adjoin E ({θ} : Set K) = ⊤) (l : Ω[K⁄k] →ₗ[K] K)
    (hl : l (KaehlerDifferential.D k K τ) = 1) {w : Ω[K⁄k]} (hw : w ∈ Corollaries.Curves.regularDifferentials k K)
    {O : ValuationSubring K} (hO : AlgebraMapCondition_8 k K O) (hnposInProof : τ ∈ O) :
    aeval θ (derivative (minpoly E θ)) ^ 2 * l w ∈ O := by
  subst hE
  exact aevalMemO_3 hτ hθ hgen l hl hw hO hnposInProof

theorem univLeAdd [CharZero k] (hK : IntermediateFieldTrdegClosedTrdeg k K) {τ : K} (hτ : Transcendental k τ) :
    ∃ l : Ω[K⁄k] →ₗ[K] K, l (KaehlerDifferential.D k K τ) = 1 ∧
      ∀ w, w = l w • KaehlerDifferential.D k K τ := by
  obtain ⟨hNeInProof, hspanImpl⟩ := trdegNeZero k K hK τ hτ
  let b : Module.Basis Unit K Ω[K⁄k] := Module.Basis.mk (v := fun _ ↦ KaehlerDifferential.D k K τ)
    (linearIndependent_unique_iff.2 hNeInProof) (fun w _ ↦ by
      obtain ⟨s, rfl⟩ := hspanImpl w
      exact Submodule.smul_mem _ s (Submodule.subset_span ⟨(), rfl⟩))
  have hb : b () = KaehlerDifferential.D k K τ := Module.Basis.mk_apply _ _ _
  refine ⟨b.coord (), ?_, fun w ↦ ?_⟩
  · rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  · conv_lhs => rw [CharZeroTranscendentalCondition_4.wEqRepr_2 b w]
    rw [hb, Module.Basis.coord_apply]

theorem finiteDimensionalGtCoord {G : k[X][X]} {t y : K} (hM : Corollaries.Curves.IsModel G t y) :
    FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem coeInsertCoeSingleton {G : k[X][X]} {t y : K} (hC : Corollaries.Curves.IsCurveFunctionField k K)
    (hM : Corollaries.Curves.IsModel G t y) : IntermediateFieldTrdegClosedTrdeg k K where
  fg := by
    classical
    refine ⟨{t, y}, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact hM.adjoin_eq
  trdeg := CharZeroTranscendentalCondition_4.trdegEqOne t hM.transcendental (finiteDimensionalGtCoord hM)
  closed := fun x hx ↦ hC.2 x hx

theorem isIntegralAdjoin_31 {τ y : K} (hτ : Transcendental k τ) (Q : k[X][X])
    (hQ : Q.eval₂ (aeval τ : k[X] →ₐ[k] K).toRingHom y = 0) :
    IsIntegral (Algebra.adjoin k ({τ} : Set K)) (aeval τ Q.leadingCoeff * y) := by
  let φ : k[X] →ₐ[k] Algebra.adjoin k ({τ} : Set K) := aeval ⟨τ, Algebra.self_mem_adjoin_singleton k τ⟩
  have hφ : ∀ p, (φ p : K) = aeval τ p := fun p ↦ aeval_subalgebra_coe p _ _
  have hinj : Function.Injective φ := fun p q h ↦
    transcendental_iff_injective.1 hτ (by rw [← hφ, ← hφ, h])
  have h := isIntegral_leadingCoeff_smul (Q.map φ.toRingHom) y (by
    rw [aeval_def, eval₂_map]
    convert hQ using 2
    exact RingHom.ext hφ)
  rw [leadingCoeff_map_of_injective hinj, Algebra.smul_def] at h
  rwa [show algebraMap _ K (φ.toRingHom Q.leadingCoeff) = aeval τ Q.leadingCoeff from hφ _] at h

theorem intermediateFieldEqTop_23 {E : IntermediateField k K} {e y : K} (he : e ∈ E) (he0 : e ≠ 0)
    (hy : IntermediateField.adjoin E ({y} : Set K) = ⊤) :
    IntermediateField.adjoin E ({e * y} : Set K) = ⊤ := by
  refine top_le_iff.1 (hy ▸ (IntermediateField.adjoin_simple_le_iff.2 ?_))
  have hinv : e⁻¹ ∈ IntermediateField.adjoin E ({e * y} : Set K) :=
    IntermediateField.algebraMap_mem _ (⟨e⁻¹, E.inv_mem he⟩ : E)
  have key := mul_mem hinv (IntermediateField.mem_adjoin_simple_self E (e * y))
  rwa [show e⁻¹ * (e * y) = y by field_simp] at key

theorem intermediateFieldEqTop_20 {G : k[X][X]} {t y : K} (hM : Corollaries.Curves.IsModel G t y) :
    IntermediateField.adjoin k⟮t⟯ ({y} : Set K) = ⊤ := by
  apply IntermediateField.restrictScalars_injective k
  rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
  exact hM.adjoin_eq

theorem aevalEqNatDegree_2 {E : Type} [Field E] [Algebra E K] (p : E[X]) (c : E) (x : K) :
    c • aeval (c • x) (derivative (p.scaleRoots c)) = c ^ p.natDegree • aeval x (derivative p) := by
  have h : (p.scaleRoots c).comp (C c * X) = C c ^ p.natDegree * p := by
    have := scaleRoots_eval₂_mul (p := p) (C : E →+* E[X]) X c
    rwa [eval₂_C_X] at this
  have h1 : C c * (derivative (p.scaleRoots c)).comp (C c * X) = C (c ^ p.natDegree) * derivative p := by
    have := congrArg derivative h
    rwa [derivative_comp, derivative_C_mul_X, ← C_pow, derivative_C_mul] at this
  have h2 := congrArg (aeval x) h1
  rw [map_mul, map_mul, aeval_C, aeval_C, aeval_comp, map_mul, aeval_C, aeval_X] at h2
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  exact h2

theorem aevalIdentity_81 {t : K} (ht0Impl : t ≠ 0) {n : ℕ} {p : k[X]} (hp : p.natDegree ≤ n) :
    aeval t⁻¹ (reflect n p) = aeval t p / t ^ n := by
  let : Invertible t := invertibleOfNonzero ht0Impl
  have h := eval₂_reflect_mul_pow (algebraMap k K) t n p hp
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, eq_div_iff (pow_ne_zero _ ht0Impl)]
  exact h

def rangeNatDegree_12 (n : ℕ) (G : k[X][X]) : k[X][X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), C (reflect n (G.coeff i)) * X ^ i

theorem evalIdentity_277 {t y : K} (ht0Impl : t ≠ 0) {n : ℕ} {G : k[X][X]}
    (hG : ∀ i, (G.coeff i).natDegree ≤ n) :
    (rangeNatDegree_12 n G).eval₂ (aeval t⁻¹ : k[X] →ₐ[k] K).toRingHom y =
      G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y / t ^ n := by
  rw [rangeNatDegree_12, eval₂_finsetSum, G.eval₂_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aevalIdentity_81 ht0Impl (hG i)]
  ring

theorem leadingCoeffEqReflect {n : ℕ} {G : k[X][X]} (hG0Impl : G ≠ 0) :
    (rangeNatDegree_12 n G).leadingCoeff = reflect n G.leadingCoeff := by
  have hcoeff : (rangeNatDegree_12 n G).coeff G.natDegree = reflect n G.leadingCoeff := by
    rw [rangeNatDegree_12, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    simp only [Finset.sum_ite_eq, Finset.self_mem_range_succ, ↓reduceIte]
    rfl
  have hNeInProof : reflect n G.leadingCoeff ≠ 0 := by
    rw [Ne, reflect_eq_zero_iff]
    exact leadingCoeff_ne_zero.2 hG0Impl
  have hdegImpl : (rangeNatDegree_12 n G).natDegree ≤ G.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero hdegImpl (hcoeff ▸ hNeInProof), hcoeff]

end TopologicalSpaceSpaceCondition_3

open TopologicalSpaceSpaceCondition_3 in
theorem charZeroCharZeroOfInjectiveAlgebra_2 : TopologicalSpaceSpaceCondition_3 := by
  intro n
  refine ⟨n * (2 * n ^ 2 + 1), ?_⟩
  intro F K _ _ _ _ G t y hC hM hdegImpl
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := finiteDimensionalGtCoord hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : IntermediateFieldTrdegClosedTrdeg F K := coeInsertCoeSingleton hC hM
  have ht0Impl : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have hInjectiveIdentity_19 := transcendental_iff_injective.1 ht
  have hG0Impl : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hLeadingCoeffNeLeadingCoeffNeZero : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG0Impl
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _ (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have hAevalNeMapZero_3 : aeval t G.leadingCoeff ≠ 0 := fun h ↦ hLeadingCoeffNeLeadingCoeffNeZero (hInjectiveIdentity_19 (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := isIntegralAdjoin_31 ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    intermediateFieldEqTop_23 (hmem _) hAevalNeMapZero_3 (intermediateFieldEqTop_20 hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have hValueNonneg : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have hMinpolyEqNatDegree_2 : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, hlt1, hlt⟩ := univLeAdd hK ht
  have hFiniteDimensionalEqBy : ∀ w ∈ Corollaries.Curves.regularDifferentials F K, δ ^ 2 * lt w ∈ valuationSubringInProof_23 F K t :=
    fun w hw O hO hOMembership_3 ↦ aevalMemO_3 ht hzint hgen lt hlt1 hw hO hOMembership_3
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨lieSubalgebraLieSpan, hLam_19, -⟩ := univLeAdd hK hu
  have hDt : lieSubalgebraLieSpan (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) = t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ ht0Impl, Derivation.map_one_eq_zero]
    have h1 := congrArg lieSubalgebraLieSpan h0
    rw [map_zero, map_add, map_smul, map_smul, hLam_19, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * lieSubalgebraLieSpan (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc lieSubalgebraLieSpan (KaehlerDifferential.D F K t) = t * (t⁻¹ * lieSubalgebraLieSpan (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, lieSubalgebraLieSpan w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, hDt, smul_eq_mul, mul_comm]
  have hgen0 : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    ht0Impl (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have hcKImpl : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ hgen0)
  set θ := c • z with hθ
  have hMulIdentity_20 : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← hcKImpl]; rfl
  have hintInProof : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := isIntegralAdjoin_31 hu (rangeNatDegree_12 n G)
      (by rw [evalIdentity_277 ht0Impl hdegImpl.2, hM.root, zero_div])
    rw [leadingCoeffEqReflect hG0Impl, aevalIdentity_81 (p := G.leadingCoeff) ht0Impl (hdegImpl.2 G.natDegree)] at h
    rw [hMulIdentity_20, hz]
    convert h using 1
    field_simp
  have hIntermediateFieldEqTop_13 : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [hMulIdentity_20]
    exact intermediateFieldEqTop_23 (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ ht0Impl)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with hLe_2
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := aevalEqNatDegree_2 (minpoly F⟮t⟯ z) c z
    rw [← h1, hMinpolyEqNatDegree_2] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [hcKImpl] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ ht0Impl
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ Corollaries.Curves.regularDifferentials F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ valuationSubringInProof_26 F K t := by
    intro w hw O hO hOMembership_3
    have hMemOrInvMemIdentity : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left hOMembership_3
    have h := aevalMemO_5 hu heq hintInProof hIntermediateFieldEqTop_13 lieSubalgebraLieSpan hLam_19 hw hO hMemOrInvMemIdentity
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := hdegImpl.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 := ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have hpowImpl : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [hpowImpl]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * lieSubalgebraLieSpan w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem hMemOrInvMemIdentity j))
  obtain ⟨m₁, e, he1, he2Impl, hExpIdentity_2⟩ := finiteDimensionalCharZero F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, hf3Impl⟩ := toAlgebraOfAlgebraMapEq_2 F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 he2Impl.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, hred⟩ := uniformPointsMatrix algebraMapRatFunc_2 F K hK t ht m₂ e f he1 he2Impl hExpIdentity_2 hf1 hf2 hf3Impl
  obtain ⟨ω', d', l₀, hnb⟩ := transferInProof_2 closedIsIntegral F K hK t ht m₂ ω d hred
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have hToNatIdentity : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply, IntermediateField.algebraMap_apply, hToNatIdentity]
  have hcoord : ∀ x ∈ valuationSubringInProof_23 F K t, x * (t ^ M)⁻¹ ∈ valuationSubringInProof_26 F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', hb0Impl, hab, hLogEqBy_8⟩ := (hnb.inf _).1 hx'
    have hPowEqPolynomial_2 : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [hPowEqPolynomial_2] at hLogEqBy_8
    have hrepr : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hToNatIdentity]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hLogEqBy_8]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, hToNatIdentity]
        ring
      rw [e1, e2]
    have hcoImpl := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at hcoImpl
    rw [hcoe, hcoe, hcoe, hToNatIdentity] at hcoImpl
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ hb0Impl l (hInjectiveIdentity_19 (h.trans (map_zero _).symm))
    have aevalEqEvalEval : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply hInjectiveIdentity_19
      simp only [map_mul, map_pow, aeval_X]
      field_simp at hcoImpl
      linear_combination hcoImpl
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), hrepr.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at aevalEqEvalEval
      exact mul_ne_zero (mul_ne_zero hp0 (hb0Impl l)) (pow_ne_zero _ X_ne_zero) aevalEqEvalEval
    have h1 := congrArg natDegree aevalEqEvalEval
    rw [natDegree_mul (mul_ne_zero hp0 (hb0Impl l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (hb0Impl l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have hFinrankEqBy_10 : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply, algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ hValueNonneg), zero_smul]
  have hrange : ∀ w ∈ Corollaries.Curves.regularDifferentials F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using hcoord _ (hFiniteDimensionalEqBy w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : Corollaries.Curves.regularDifferentials F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc Corollaries.Curves.functionFieldGenus F K = Module.finrank F (Corollaries.Curves.regularDifferentials F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := hFinrankEqBy_10
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact hdegImpl.1

end Arithmetic.CurveFunctionFields
