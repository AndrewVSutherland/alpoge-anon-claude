module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

@[expose] public section

namespace Arithmetic.V.DerivationCharZeroTheory

open MvPolynomial IsLocalRing

section Fractions

variable {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ} (T : Fin s → K) {q : MvPolynomial (Fin s) κ}

def subalgebraInProof_263 (hq : Prime q) : Subalgebra ℚ K where
  carrier := {x | ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hb0Impl, hx⟩ ⟨c, d, hd, hd0Impl, hy⟩
    refine ⟨a * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero hb0Impl hd0Impl, ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, b, hb, hb0Impl, hx⟩ ⟨c, d, hd, hd0Impl, hy⟩
    refine ⟨a * d + b * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero hb0Impl hd0Impl, ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' r := ⟨C (algebraMap ℚ κ r), 1, hq.not_dvd_one, by simp, by
    rw [map_one, mul_one, aeval_C, IsScalarTower.algebraMap_apply ℚ κ K]⟩

theorem subalgebraIffMvPolynomial (hq : Prime q) {x : K} :
    x ∈ subalgebraInProof_263 T hq ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a :=
  Iff.rfl

noncomputable def derivationInProof_2 (hq : Prime q) : MvPolynomial (Fin s) κ →+* subalgebraInProof_263 T hq :=
  (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K).toRingHom.codRestrict (subalgebraInProof_263 T hq) fun p =>
    ⟨p, 1, hq.not_dvd_one, by simp, by simp⟩

noncomputable instance (hq : Prime q) : Algebra (MvPolynomial (Fin s) κ) (subalgebraInProof_263 T hq) := (derivationInProof_2 T hq).toAlgebra

theorem iNeAlgebraMap (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) (hq : Prime q) :
    IsDiscreteValuationRing (subalgebraInProof_263 T hq) ∧ ∀ I : Ideal (subalgebraInProof_263 T hq), I.IsPrime → I ≠ ⊥ →
      algebraMap (MvPolynomial (Fin s) κ) (subalgebraInProof_263 T hq) q ∈ I := by
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : IsLocalization.AtPrime (subalgebraInProof_263 T hq) (Ideal.span {q}) := by
    refine ⟨fun b => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · have hb : ¬ q ∣ (b : MvPolynomial (Fin s) κ) := fun h => b.2 (Ideal.mem_span_singleton.2 h)
      have hb0Impl : aeval T (b : MvPolynomial (Fin s) κ) ≠ 0 := fun h =>
        hb (by rw [hT (h.trans (map_zero _).symm)]; exact dvd_zero q)
      exact isUnit_iff_exists_inv.2 ⟨⟨(aeval T (b : MvPolynomial (Fin s) κ))⁻¹, 1, b, hb, hb0Impl, by
        rw [map_one, inv_mul_cancel₀ hb0Impl]⟩, Subtype.ext (mul_inv_cancel₀ hb0Impl)⟩
    · obtain ⟨a, b, hb, -, h⟩ := (subalgebraIffMvPolynomial T hq).1 z.2
      exact ⟨(a, ⟨b, fun hm => hb (Ideal.mem_span_singleton.1 hm)⟩), Subtype.ext h⟩
    · exact ⟨1, by rw [hT (congrArg Subtype.val h)]⟩
  have : IsLocalRing (subalgebraInProof_263 T hq) := IsLocalization.AtPrime.isLocalRing (subalgebraInProof_263 T hq) (Ideal.span {q})
  have : IsNoetherianRing (subalgebraInProof_263 T hq) :=
    IsLocalization.isNoetherianRing (Ideal.span {q}).primeCompl _ inferInstance
  have hmax : maximalIdeal (subalgebraInProof_263 T hq) = Ideal.span {algebraMap (MvPolynomial (Fin s) κ) (subalgebraInProof_263 T hq) q} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {q}) (subalgebraInProof_263 T hq), Ideal.map_span,
      Set.image_singleton]
  have hnfImpl : ¬ IsField (subalgebraInProof_263 T hq) := fun h => by
    have h0 := isField_iff_maximalIdeal_eq.1 h
    rw [hmax, Ideal.span_singleton_eq_bot] at h0
    exact hq.ne_zero (hT ((congrArg Subtype.val h0).trans (map_zero (aeval T)).symm))
  have : IsDiscreteValuationRing (subalgebraInProof_263 T hq) :=
    ((IsDiscreteValuationRing.TFAE (subalgebraInProof_263 T hq) hnfImpl).out 1 5).2
      (⟨⟨_, hmax⟩⟩ : (maximalIdeal (subalgebraInProof_263 T hq)).IsPrincipal)
  refine ⟨inferInstance, fun I hI hI0 => ?_⟩
  rw [IsLocalRing.eq_maximalIdeal (hI.isMaximal hI0), hmax]
  exact Ideal.mem_span_singleton_self _

theorem mvPolynomialMemIntermediateField (p : MvPolynomial (Fin s) κ) : aeval T p ∈ IntermediateField.adjoin κ (Set.range T) :=
  IntermediateField.algebra_adjoin_le_adjoin κ _
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

theorem xMemIntermediateField (hq : Prime q) {x : K} (hx : x ∈ subalgebraInProof_263 T hq) :
    x ∈ IntermediateField.adjoin κ (Set.range T) := by
  obtain ⟨a, b, -, hb0Impl, h⟩ := (subalgebraIffMvPolynomial T hq).1 hx
  rw [eq_div_of_mul_eq hb0Impl h]
  exact div_mem (mvPolynomialMemIntermediateField T a) (mvPolynomialMemIntermediateField T b)

noncomputable instance (hq : Prime q) : Algebra (subalgebraInProof_263 T hq) (IntermediateField.adjoin κ (Set.range T)) :=
  RingHom.toAlgebra
    { toFun := fun x => ⟨x, xMemIntermediateField T hq x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

instance (hq : Prime q) : IsScalarTower (subalgebraInProof_263 T hq) (IntermediateField.adjoin κ (Set.range T)) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem isFractionRingSubalgebra (hq : Prime q) :
    IsFractionRing (subalgebraInProof_263 T hq) (IntermediateField.adjoin κ (Set.range T)) := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by
    have hxy : (x : K) = y := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    rw [Subtype.ext hxy]⟩⟩
  · refine IsUnit.mk0 _ fun h => nonZeroDivisors.coe_ne_zero y ?_
    have hy : ((y : subalgebraInProof_263 T hq) : K) = 0 := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    exact Subtype.ext hy
  · obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    by_cases hb0Impl : aeval T b = 0
    · refine ⟨(0, 1), Subtype.ext ?_⟩
      simp [hz, hb0Impl]
    · refine ⟨(derivationInProof_2 T hq a, ⟨derivationInProof_2 T hq b, mem_nonZeroDivisors_of_ne_zero fun h => hb0Impl (congrArg Subtype.val h)⟩),
        Subtype.ext ?_⟩
      show (z : K) * aeval T b = aeval T a
      rw [hz, div_mul_cancel₀ _ hb0Impl]

theorem finiteDimensionalIntermediateField_14 (hK : (⊤ : IntermediateField κ K).FG) (hT : IsTranscendenceBasis κ T) :
    FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := by
  obtain ⟨S, hS⟩ := hK
  have := hT.isAlgebraic_field
  have htop : IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ IntermediateField.adjoin κ (S : Set K) := hS ▸ IntermediateField.mem_top
    exact (IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ (S : Set K)) :
      IntermediateField.adjoin κ (S : Set K) ≤
        (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)).restrictScalars κ) hx
  have hfd : FiniteDimensional (IntermediateField.adjoin κ (Set.range T))
      (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional

theorem cNotMemSubalgebra (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) {c : K}
    (hc : c ∈ IntermediateField.adjoin κ (Set.range T)) (hCNotMemAdjoin : c ∉ Algebra.adjoin κ (Set.range T)) :
    ∃ (p : MvPolynomial (Fin s) κ) (hp : Prime p), c ∉ subalgebraInProof_263 T hp := by
  let D : Set (MvPolynomial (Fin s) κ) := {b | b ≠ 0 ∧ ∃ a : MvPolynomial (Fin s) κ, c * aeval T b = aeval T a}
  have hD : D.Nonempty := by
    obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    have hb0Impl : aeval T b ≠ 0 := fun h => hCNotMemAdjoin (by rw [hz, h, div_zero]; exact zero_mem _)
    exact ⟨b, fun h => hb0Impl (by rw [h, map_zero]), a, by rw [hz, div_mul_cancel₀ _ hb0Impl]⟩
  obtain ⟨b, ⟨hb0Impl, a, hab⟩, hminImpl⟩ := wellFounded_dvdNotUnit.has_min D hD
  have hbu : ¬ IsUnit b := by
    rintro ⟨u, rfl⟩
    apply hCNotMemAdjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine (AlgHom.mem_range _).2 ⟨a * ↑u⁻¹, ?_⟩
    rw [map_mul, ← hab, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  obtain ⟨p, hpi, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb0Impl
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  refine ⟨p, hp, fun hcp => ?_⟩
  obtain ⟨a', b', hb', -, hab'⟩ := (subalgebraIffMvPolynomial T hp).1 hcp
  have key : a * b' = a' * b := hT (by rw [map_mul, map_mul, ← hab, ← hab']; ring)
  obtain ⟨a₁, rfl⟩ : p ∣ a :=
    (hp.dvd_or_dvd (by rw [key]; exact dvd_mul_of_dvd_right hpb a')).resolve_right hb'
  obtain ⟨b₁, rfl⟩ := hpb
  have hp0 : aeval T p ≠ 0 := fun h => hp.ne_zero (hT (h.trans (map_zero _).symm))
  rw [map_mul, map_mul] at hab
  refine hminImpl b₁ ⟨right_ne_zero_of_mul hb0Impl, a₁, mul_left_cancel₀ hp0 ?_⟩
    ⟨right_ne_zero_of_mul hb0Impl, p, hpi.not_isUnit, mul_comm _ _⟩
  rw [← hab]
  ring

theorem minpolyNotMemAdjoin {ρ : K} (hρ : ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ)
    (isIntegralIntermediateField_3 : IsIntegral (IntermediateField.adjoin κ (Set.range T)) ρ) :
    ∃ n, ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ Algebra.adjoin κ (Set.range T) := by
  by_contra! h
  apply hρ
  have hlift : (minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).map
      (algebraMap (IntermediateField.adjoin κ (Set.range T)) K) ∈
        Polynomial.lifts (algebraMap (Algebra.adjoin κ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift ((minpoly.monic isIntegralIntermediateField_3).map _)
  refine ⟨f, hfm, ?_⟩
  rw [← Polynomial.eval_map, hf, Polynomial.eval_map_algebraMap, minpoly.aeval]

theorem notIsIntegralSubalgebra (hq : Prime q) [IsIntegrallyClosed (subalgebraInProof_263 T hq)] {ρ : K} {n : ℕ}
    (hc : ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ subalgebraInProof_263 T hq) :
    ¬ IsIntegral (subalgebraInProof_263 T hq) ρ := by
  intro h
  have := isFractionRingSubalgebra T hq
  apply hc
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (IntermediateField.adjoin κ (Set.range T)) h,
    Polynomial.coeff_map]
  exact ((minpoly (subalgebraInProof_263 T hq) ρ).coeff n).2

end Fractions

section ArithmeticCardConditionCarrier

open IsDedekindDomain

theorem injectiveAeval : CharZeroIntermediateFieldCondition_12 := by
  classical
  intro K _ _ κ hK s T hT ρ hρ
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K) := hT.1
  have : FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := finiteDimensionalIntermediateField_14 T hK hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin κ (Set.range T)) K := hT.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin κ (Set.range T)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨n, hn⟩ := minpolyNotMemAdjoin T hρ (Algebra.IsIntegral.isIntegral ρ)
  obtain ⟨q, hq, hcqImpl⟩ :=
    cNotMemSubalgebra T hinj ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n).2 hn
  obtain ⟨isDiscreteValuationRingComap_4, hprime⟩ := iNeAlgebraMap T hinj hq
  have := isDiscreteValuationRingComap_4
  have := isFractionRingSubalgebra T hq
  have hRStrictBound : ¬ IsIntegral (subalgebraInProof_263 T hq) ρ := notIsIntegralSubalgebra T hq hcqImpl
  have : IsDedekindDomain (integralClosure (subalgebraInProof_263 T hq) K) :=
    integralClosure.isDedekindDomain (subalgebraInProof_263 T hq) (IntermediateField.adjoin κ (Set.range T)) K
  have : IsFractionRing (integralClosure (subalgebraInProof_263 T hq) K) K :=
    integralClosure.isFractionRing_of_finite_extension (IntermediateField.adjoin κ (Set.range T)) K
  have : Module.Finite (subalgebraInProof_263 T hq) (integralClosure (subalgebraInProof_263 T hq) K) :=
    IsIntegralClosure.finite (subalgebraInProof_263 T hq) (IntermediateField.adjoin κ (Set.range T)) K
      (integralClosure (subalgebraInProof_263 T hq) K)
  obtain ⟨v, hvImpl⟩ : ∃ v : HeightOneSpectrum (integralClosure (subalgebraInProof_263 T hq) K), 1 < v.valuation K ρ := by
    by_contra! h
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (HeightOneSpectrum.mem_integers_of_valuation_le_one K ρ h)
    exact hRStrictBound (by rw [← hb]; exact b.2)
  have hqv : v.valuation K (aeval T q) < 1 := by
    have hmem : algebraMap (subalgebraInProof_263 T hq) (integralClosure (subalgebraInProof_263 T hq) K)
        (algebraMap (MvPolynomial (Fin s) κ) (subalgebraInProof_263 T hq) q) ∈ v.asIdeal := by
      rw [← Ideal.mem_comap]
      exact hprime _ (by have := v.isPrime; infer_instance) fun h => v.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
    exact (v.valuation_lt_one_iff_mem _).2 hmem
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := subalgebraInProof_263 T hq) (M := integralClosure (subalgebraInProof_263 T hq) K)
  refine ⟨q, v.valuation K, subalgebraInProof_263 T hq, (integralClosure (subalgebraInProof_263 T hq) K).restrictScalars ℚ,
    Finset.univ.image fun i => (g i : K), hq, hvImpl, hqv, fun x => ?_, fun x => ?_, fun x => ?_,
    fun b hb => v.valuation_le_one ⟨b, hb⟩, fun x hx => ?_⟩
  · rw [subalgebraIffMvPolynomial]
    constructor
    · rintro ⟨a, b, hb, -, h⟩
      exact ⟨a, b, hb, h⟩
    · rintro ⟨a, b, hb, h⟩
      exact ⟨a, b, hb, fun h0 => hb (by rw [hinj (h0.trans (map_zero _).symm)]; exact dvd_zero q), h⟩
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Subalgebra.mem_restrictScalars]
    constructor
    · intro hx
      have h1 : (⟨x, hx⟩ : integralClosure (subalgebraInProof_263 T hq) K) ∈ Submodule.span (subalgebraInProof_263 T hq) (Set.range g) := by
        rw [hg]
        exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := (integralClosure (subalgebraInProof_263 T hq) K).val.toLinearMap) h1
      rwa [Submodule.map_span, ← Set.range_comp] at h2
    · intro hx
      exact (Submodule.span_le (p := Subalgebra.toSubmodule (integralClosure (subalgebraInProof_263 T hq) K))).2
        (by rintro _ ⟨i, rfl⟩; exact (g i).2) hx
  · obtain ⟨a, d, h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v x hx.le
    refine ⟨_, a.2, _, (d : integralClosure (subalgebraInProof_263 T hq) K).2, ?_, h⟩
    exact le_antisymm (v.valuation_le_one _) (not_lt.1 fun hlt => d.2 ((v.valuation_lt_one_iff_mem _).1 hlt))

end ArithmeticCardConditionCarrier

end Arithmetic.V.DerivationCharZeroTheory
