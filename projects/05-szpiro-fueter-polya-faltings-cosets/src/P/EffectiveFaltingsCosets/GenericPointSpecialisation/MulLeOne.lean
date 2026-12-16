module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CharZeroMvPolynomialCondition_18
open scoped WithZero

open Polynomial IsDedekindDomain

variable {E K : Type} [Field E] [Field K] [Algebra E K]

private theorem existsRangeAlgebraicIndependent {u : K} (hu : Transcendental E u) :
    ∃ (E' : IntermediateField E K) (ι : Type) (x : ι → K), IsTranscendenceBasis E x ∧ Transcendental E' u ∧
      ∀ i, x i = u ∨ x i ∈ E' := by
  have hi : AlgebraicIndepOn E id ({u} : Set K) := algebraicIndependent_unique_type_iff.mpr hu
  obtain ⟨T, logNumberField_3, hT⟩ := exists_isTranscendenceBasis_superset hi
  set i₀ : T := ⟨u, logNumberField_3 rfl⟩
  refine ⟨IntermediateField.adjoin E (((↑) : T → K) '' {i₀}ᶜ), T, (↑), hT, ?_, fun i => ?_⟩
  · exact IntermediateField.transcendental_adjoin_iff.mpr (hT.1.transcendental_adjoin (i := i₀) (by simp))
  · by_cases h : i = i₀
    · left
      rw [h]
    · right
      exact IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩

private theorem finiteDimensionalInProof_22 {F₀ : Type} [Field F₀] [Algebra F₀ K] [Algebra.IsAlgebraic F₀ K] {n : Type}
    [Finite n] {ξ : n → K} (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hE : ∀ e : E, algebraMap E K e ∈ (algebraMap F₀ K).range) : FiniteDimensional F₀ K := by
  have htop : IntermediateField.adjoin F₀ (Set.range ξ) = ⊤ := by
    rw [eq_top_iff]
    let L := (IntermediateField.adjoin F₀ (Set.range ξ)).toSubfield.toIntermediateField (K := E) fun e => by
      obtain ⟨f, hf⟩ := hE e
      rw [← hf]
      exact IntermediateField.algebraMap_mem _ _
    have hle : IntermediateField.adjoin E (Set.range ξ) ≤ L :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ (Set.range ξ))
    rw [hξ] at hle
    intro y _
    exact hle (IntermediateField.mem_top (x := y))
  have : FiniteDimensional F₀ (IntermediateField.adjoin F₀ (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  rw [htop] at this
  exact (IntermediateField.topEquiv (F := F₀) (E := K)).toLinearEquiv.finiteDimensional

private theorem notIsIntegral {F : Type} [Field F] [Algebra F K] [Algebra F[X] K] {u : K}
    (hA : ∀ q : F[X], algebraMap F[X] K q = aeval u q) (injectiveAlgebraMap_28 : Function.Injective (algebraMap F[X] K))
    (hu0 : u ≠ 0) : ¬ IsIntegral F[X] u⁻¹ := by
  rintro ⟨p, hpmImpl, hp⟩
  haveI := invertibleOfNonzero (inv_ne_zero hu0)
  have modInProof : algebraMap F[X] K X = u := by rw [hA, aeval_X]
  have h1 : eval₂ (algebraMap F[X] K) u p.reverse = 0 := by
    have := eval₂_reverse_mul_pow (algebraMap F[X] K) u⁻¹ p
    rw [hp, invOf_eq_inv, inv_inv] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ (inv_ne_zero hu0))
  rw [← modInProof, eval₂_at_apply] at h1
  have h2 : p.reverse.eval X = 0 := injectiveAlgebraMap_28 (by rw [h1, map_zero])
  have h3 := congrArg (fun q : F[X] => q.coeff 0) h2
  rw [← divX_mul_X_add p.reverse, eval_add, eval_mul, eval_X, eval_C, coeff_zero_reverse, hpmImpl.leadingCoeff]
    at h3
  simp at h3

private theorem algebraicClosureLePow {F : Type} [Field F] [Algebra F K] [Algebra F[X] K] {u : K}
    (hA : ∀ q : F[X], algebraMap F[X] K q = aeval u q) (injectiveAlgebraMap_28 : Function.Injective (algebraMap F[X] K))
    [Algebra.IsAlgebraic F[X] K] (v : Valuation K ℤᵐ⁰) (algebraMapInProof_153 : ∀ a : F[X], v (algebraMap F[X] K a) ≤ 1)
    (hvu : v u < 1) {y : K} (hy : v y ≤ 1) : ∃ f : F[X], f ≠ 0 ∧ v (aeval y f) < 1 := by
  classical
  have modInProof : algebraMap F[X] K X = u := by rw [hA, aeval_X]
  have hAC : ∀ e : F, algebraMap F[X] K (C e) = algebraMap F K e := fun e => by rw [hA, aeval_C]
  obtain ⟨p, hp0, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F[X]) y
  set q := p.primPart with circleMapInProof_6
  have hqyImpl : aeval y q = 0 := by
    have hc : algebraMap F[X] K p.content ≠ 0 :=
      (map_ne_zero_iff _ injectiveAlgebraMap_28).mpr ((Polynomial.content_eq_zero_iff).not.mpr hp0)
    rw [p.eq_C_content_mul_primPart, map_mul, aeval_C] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left hc
  set f := q.map (evalRingHom 0) with eNNReal_17
  have rEqZero : f ≠ 0 := by
    intro hf
    have hdvd : C X ∣ q := by
      rw [C_dvd_iff_dvd_coeff]
      intro k
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      have := congrArg (fun g => g.coeff k) hf
      simpa [eNNReal_17, coeff_map] using this
    exact not_isUnit_X (p.isPrimitive_primPart X hdvd)
  refine ⟨f, rEqZero, ?_⟩
  have hsplit : ∀ a : F[X], algebraMap F[X] K a = algebraMap F K (a.coeff 0) + u * algebraMap F[X] K (divX a) := by
    intro a
    conv_lhs => rw [← divX_mul_X_add a]
    rw [map_add, map_mul, modInProof, hAC]
    ring
  have hdegImpl : f.natDegree < q.natDegree + 1 := Nat.lt_succ_of_le natDegree_map_le
  have key : aeval y f = -(u * ∑ k ∈ Finset.range (q.natDegree + 1),
      algebraMap F[X] K (divX (q.coeff k)) * y ^ k) := by
    have h1 := aeval_eq_sum_range (p := q) y
    rw [hqyImpl] at h1
    rw [aeval_eq_sum_range' hdegImpl, eq_neg_iff_add_eq_zero, Finset.mul_sum, ← Finset.sum_add_distrib, h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, hsplit (q.coeff k), eNNReal_17, coeff_map, coe_evalRingHom,
      ← coeff_zero_eq_eval_zero]
    ring
  rw [key, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le hvu (v.map_sum_le fun k _ => ?_)
  rw [map_mul, map_pow]
  exact mul_le_one' (algebraMapInProof_153 _) (pow_le_one' hy k)

private theorem ptsLeEval {A B R' : Type} [CommRing A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Algebra B K] [IsFractionRing B K] [Algebra A K] [IsScalarTower A B K] [Module.Finite A B] [CommRing R']
    [Algebra R' K] (P : HeightOneSpectrum B) (D : Derivation R' K K)
    (hDA : ∀ a : A, ∃ a' : A, D (algebraMap A K a) = algebraMap A K a') :
    ∃ c : K, c ≠ 0 ∧ ∀ x, P.valuation K x ≤ 1 → P.valuation K (c * D x) ≤ 1 := by
  classical
  have hBK : ∀ a : A, algebraMap A K a = algebraMap B K (algebraMap A B a) :=
    fun a => IsScalarTower.algebraMap_apply _ _ _ _
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  choose num den hden hnd using fun b : B => IsFractionRing.div_surjective (A := B) (D (algebraMap B K b))
  set cBImpl := ∏ b ∈ S, den b with denInProof_17
  have hden0Impl : ∀ b, algebraMap B K (den b) ≠ 0 := fun b =>
    (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr (nonZeroDivisors.ne_zero (hden b))
  have hAlgebraMapDistinct_36 : algebraMap B K cBImpl ≠ 0 := by
    rw [denInProof_17, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => hden0Impl b
  have hcSImpl : ∀ b ∈ S, ∃ z : B, algebraMap B K cBImpl * D (algebraMap B K b) = algebraMap B K z := by
    intro b hb
    refine ⟨num b * ∏ b' ∈ S.erase b, den b', ?_⟩
    rw [← hnd b, denInProof_17, ← Finset.mul_prod_erase S den hb, map_mul, map_mul]
    calc _ = algebraMap B K (num b) * algebraMap B K (∏ b' ∈ S.erase b, den b') *
          (algebraMap B K (den b) / algebraMap B K (den b)) := by ring
      _ = _ := by rw [div_self (hden0Impl b), mul_one]
  have hAlgebraMapIdentity_65 : ∀ b : B, ∃ z : B, algebraMap B K cBImpl * D (algebraMap B K b) = algebraMap B K z := by
    intro b
    have hb : b ∈ Submodule.span A (S : Set B) := hS ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb => exact hcSImpl b hb
    | zero => exact ⟨0, by simp⟩
    | add b b' _ _ hb hb' =>
      obtain ⟨z, hz⟩ := hb
      obtain ⟨z', hz'⟩ := hb'
      refine ⟨z + z', ?_⟩
      rw [map_add (algebraMap B K) b b', map_add D, mul_add, hz, hz', map_add (algebraMap B K) z z']
    | smul a b _ hb =>
      obtain ⟨z, hz⟩ := hb
      obtain ⟨a', ha'⟩ := hDA a
      refine ⟨algebraMap A B a * z + b * cBImpl * algebraMap A B a', ?_⟩
      have e1 : algebraMap B K (a • b) = algebraMap A K a * algebraMap B K b := by
        rw [Algebra.smul_def, map_mul, ← hBK]
      rw [e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha', map_add, map_mul, map_mul, map_mul, ← hBK, ← hBK,
        ← hz]
      ring
  refine ⟨algebraMap B K cBImpl, hAlgebraMapDistinct_36, fun y hy => ?_⟩
  obtain ⟨n', d', hToListEqSublist⟩ := P.exists_primeCompl_mul_eq_of_integer (K := K) y hy
  have hd1Impl : P.valuation K (algebraMap B K d') = 1 := (P.valuation_eq_one_iff_notMem).mpr d'.2
  have hd0Impl : algebraMap B K d' ≠ 0 := by
    intro h
    rw [h, map_zero] at hd1Impl
    exact zero_ne_one hd1Impl
  obtain ⟨instMaxInProof_2, hznImpl⟩ := hAlgebraMapIdentity_65 n'
  obtain ⟨cardIdentityEqZero, distMvPolynomial⟩ := hAlgebraMapIdentity_65 d'
  have hDy : algebraMap B K cBImpl * D y = (algebraMap B K instMaxInProof_2 - y * algebraMap B K cardIdentityEqZero) / algebraMap B K d' := by
    have := congrArg D hToListEqSublist
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at this
    rw [eq_div_iff hd0Impl, ← hznImpl, ← distMvPolynomial, ← this]
    ring
  rw [hDy, map_div₀, hd1Impl, div_one]
  refine ((P.valuation K).map_sub _ _).trans (max_le (P.valuation_le_one (K := K) _) ?_)
  rw [map_mul]
  exact mul_le_one' hy (P.valuation_le_one (K := K) _)

theorem mulLeOne_6 [CharZero E] {n : Type}
    [Finite n] {ξ : n → K} (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {s : K} (hs : Transcendental E s) :
    ∃ (E' : IntermediateField E K) (v : Valuation K ℤᵐ⁰) (π : K) (D : Derivation E' K K) (c : K),
      v π = WithZero.exp (-1 : ℤ) ∧ (∀ e : E', v e ≤ 1) ∧ 1 < v s ∧
      (∀ x, v x ≤ 1 → ∃ f : Polynomial E', f ≠ 0 ∧ v (Polynomial.aeval x f) < 1) ∧
      D ≠ 0 ∧ c ≠ 0 ∧ ∀ x, v x ≤ 1 → v (c * D x) ≤ 1 := by
  classical
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs isAlgebraic_zero
  set u := s⁻¹ with starProjectionInProof
  have hu0 : u ≠ 0 := inv_ne_zero hs0
  have hu : Transcendental E u := fun h => hs (by simpa [starProjectionInProof] using h.inv)
  obtain ⟨E', ι, x, hx, hIntermediateFieldIdentity_11, hAevalEqAlgebraMap_10⟩ := existsRangeAlgebraicIndependent hu
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  letI : Algebra E'[X] K := (Polynomial.aeval u).toRingHom.toAlgebra
  have hA : ∀ q : E'[X], algebraMap E'[X] K q = Polynomial.aeval u q := fun _ => rfl
  have injectiveAlgebraMap_28 : Function.Injective (algebraMap E'[X] K) := (transcendental_iff_injective).mp hIntermediateFieldIdentity_11
  have hAC : ∀ e : E', algebraMap E'[X] K (C e) = algebraMap E' K e := fun e => by rw [hA, aeval_C]
  have modInProof : algebraMap E'[X] K X = u := by rw [hA, aeval_X]
  haveI : IsScalarTower E E'[X] K := IsScalarTower.of_algebraMap_eq fun e => by
    rw [Polynomial.algebraMap_apply, hAC]
    exact IsScalarTower.algebraMap_apply E E' K e
  haveI : Algebra.IsAlgebraic E'[X] K := (hx.isAlgebraic_iff (S := E'[X])).mpr fun i => by
    rcases hAevalEqAlgebraMap_10 i with h | h
    · rw [h, ← modInProof]
      exact isAlgebraic_algebraMap _
    · rw [show x i = algebraMap E'[X] K (C ⟨x i, h⟩) from (hAC ⟨x i, h⟩).symm]
      exact isAlgebraic_algebraMap _
  haveI : FaithfulSMul E'[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr injectiveAlgebraMap_28
  letI : Algebra (FractionRing E'[X]) K := FractionRing.liftAlgebra E'[X] K
  haveI : IsScalarTower E'[X] (FractionRing E'[X]) K := FractionRing.isScalarTower_liftAlgebra E'[X] K
  haveI : Algebra.IsAlgebraic (FractionRing E'[X]) K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective E'[X] (FractionRing E'[X]))
  haveI : CharZero (FractionRing E'[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective E'[X] (FractionRing E'[X]))
  haveI : Algebra.IsSeparable (FractionRing E'[X]) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : FiniteDimensional (FractionRing E'[X]) K := finiteDimensionalInProof_22 hξ fun e =>
    ⟨algebraMap E'[X] (FractionRing E'[X]) (C (algebraMap E E' e)), by
      rw [← IsScalarTower.algebraMap_apply, hAC]
      exact (IsScalarTower.algebraMap_apply E E' K e).symm⟩
  let B := integralClosure E'[X] K
  haveI : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain E'[X] (FractionRing E'[X]) K B
  haveI : IsFractionRing B K := IsIntegralClosure.isFractionRing_of_finite_extension E'[X] (FractionRing E'[X]) K B
  haveI : Module.Finite E'[X] B := IsIntegralClosure.finite E'[X] (FractionRing E'[X]) K B
  obtain ⟨P, hP⟩ : ∃ P : HeightOneSpectrum B, 1 < P.valuation K s := by
    by_contra h
    push_neg at h
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K s h
    refine notIsIntegral hA injectiveAlgebraMap_28 hu0 ?_
    rw [starProjectionInProof, inv_inv, ← hb]
    exact b.2
  set v := P.valuation K with gramSchmidtNormedInProof_2
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
  have algebraMapInProof_153 : ∀ a : E'[X], v (algebraMap E'[X] K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply E'[X] B K]
    exact P.valuation_le_one (K := K) _
  have hvu : v u < 1 := (Valuation.one_lt_val_iff v hs0).mp hP
  obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (E := E') (C := K) (K := K)
    (algebraicIndependent_unique_type_iff.mpr hIntermediateFieldIdentity_11 : AlgebraicIndependent E' fun _ : Unit => u) fun _ => (1 : K)
  have hValuationEqOne : D u = 1 := hD ()
  obtain ⟨c, hc0, hc⟩ := ptsLeEval (A := E'[X]) (B := B) P D fun a =>
    ⟨derivative a, by rw [hA, hA, Derivation.map_aeval, hValuationEqOne, smul_eq_mul, mul_one]⟩
  refine ⟨E', v, π, D, c, hπ, fun e => ?_, hP, fun y hy => algebraicClosureLePow hA injectiveAlgebraMap_28 v algebraMapInProof_153 hvu hy, ?_, hc0, hc⟩
  · change v (algebraMap E' K e) ≤ 1
    rw [← hAC e]
    exact algebraMapInProof_153 _
  · intro h
    rw [h, Derivation.zero_apply] at hValuationEqOne
    exact zero_ne_one hValuationEqOne

end Corollaries.LogCotangent.CharZeroMvPolynomialCondition_18
