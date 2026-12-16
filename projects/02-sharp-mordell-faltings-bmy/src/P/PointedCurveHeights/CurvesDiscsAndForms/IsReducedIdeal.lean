import P.PointedCurveHeights.CurvesDiscsAndForms.GenusCondition2

open Polynomial NumberField Filter

namespace Arithmetic.MilnorWood.MarkedCurves.CharZeroIsHomogeneousCondition

private lemma squarefreeMinpoly_4 {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    [IsReduced S] {x : S} (hx : IsIntegral F x) : Squarefree (minpoly F x) := by
  intro Q hQ
  obtain ⟨Q', hQ'⟩ := hQ
  have h0 : minpoly F x ≠ 0 := minpoly.ne_zero hx
  have hzeroImpl : aeval x (Q * Q') = 0 := by
    apply IsReduced.eq_zero
    refine ⟨2, ?_⟩
    have hsq : (Q * Q') ^ 2 = minpoly F x * Q' := by rw [hQ']; ring
    rw [← map_pow, hsq, map_mul, minpoly.aeval, zero_mul]
  have hNeInProof : Q * Q' ≠ 0 := by
    rintro h
    apply h0
    rw [hQ', mul_assoc, h, mul_zero]
  have hdvd : Q * (Q * Q') ∣ 1 * (Q * Q') := by
    rw [one_mul, ← mul_assoc, ← hQ']
    exact minpoly.dvd F x hzeroImpl
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hNeInProof).1 hdvd)

private lemma monicEqDerivative {F S : Type*} [Field F] [CharZero F]
    [CommRing S] [Algebra F S] [IsReduced S] [Module.Finite F S] (x : S) :
    ∃ P U V : F[X], P.Monic ∧ aeval x P = 0 ∧ U * P + V * derivative P = 1 := by
  have hx : IsIntegral F x := .of_finite F x
  obtain ⟨U, V, h⟩ : (minpoly F x).Separable :=
    PerfectField.separable_iff_squarefree.2 (squarefreeMinpoly_4 hx)
  exact ⟨minpoly F x, U, V, minpoly.monic hx, minpoly.aeval F x, h⟩

private lemma oneBound_147 {F : Type*} [Field F] [NumberField F] (c : F) :
    ∀ᶠ w : FinitePlace F in cofinite, w c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact Eventually.of_forall fun w => by simp
  · rw [eventually_cofinite]
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw => ?_
    rw [Function.mem_mulSupport]
    intro h
    exact hw h.le

private lemma aevalEqZero_125 {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (O : Subring F) (B : Subalgebra O R) (I : Ideal R) (p : F[X]) (hp : (p.coeffs : Set F) ⊆ O)
    (b : B) (h : aeval (Ideal.Quotient.mk I (b : R)) p = 0) :
    aeval (Ideal.Quotient.mkₐ O (I.comap B.val) b) (p.toSubring O hp) = 0 := by
  rw [aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
    ← aeval_algHom_apply, ← Ideal.Quotient.eq_zero_iff_mem, ← aeval_map_algebraMap F,
    show Polynomial.map (algebraMap O F) _ = p from map_toSubring p O hp, ← Ideal.Quotient.mkₐ_eq_mk F, ← aeval_algHom_apply]
  exact h

theorem isReducedIdeal_3 : NumberFieldIdealCondition_17 := by
  intro F R _ _ _ _ T I hI hfin
  classical
  have : IsReduced (R ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 hI
  choose P U V hmonImpl oneLeExpExp hrootsInProof_8 using fun t : R =>
    monicEqDerivative (F := F) (Ideal.Quotient.mk I t)
  have logHeightLeFinrank : ∀ᶠ w : FinitePlace F in cofinite, ∀ t ∈ T,
      ∀ c ∈ (P t).coeffs ∪ (U t).coeffs ∪ (V t).coeffs, w c ≤ 1 := by
    rw [eventually_all_finset]
    intro t _
    rw [eventually_all_finset]
    intro c _
    exact oneBound_147 c
  filter_upwards [logHeightLeFinrank] with w hw O B hO hB
  subst hB
  set J := I.comap (Algebra.adjoin O (T : Set R)).val
  set f := Ideal.Quotient.mkₐ O J
  set s : Set (Algebra.adjoin O (T : Set R)) := Subtype.val ⁻¹' (T : Set R)
  have hCoeffsIdentity : ∀ t ∈ T, ∀ c ∈ (P t).coeffs ∪ (U t).coeffs ∪ (V t).coeffs, c ∈ O :=
    fun t ht c hc => (hO c).2 (hw t ht c hc)
  have hgen : ∀ b ∈ s, ∃ p q : O[X], p.Monic ∧ aeval (f b) p = 0 ∧
      aeval (f b) q * aeval (f b) (derivative p) = 1 := by
    intro b hb
    have hb' : (b : R) ∈ T := hb
    have hP : ((P b).coeffs : Set F) ⊆ O := fun c hc => hCoeffsIdentity b hb' c (by simp_all)
    have hU : ((U b).coeffs : Set F) ⊆ O := fun c hc => hCoeffsIdentity b hb' c (by simp_all)
    have hV : ((V b).coeffs : Set F) ⊆ O := fun c hc => hCoeffsIdentity b hb' c (by simp_all)
    have hrel : (U b).toSubring O hU * (P b).toSubring O hP +
        (V b).toSubring O hV * derivative ((P b).toSubring O hP) = 1 := by
      apply Polynomial.map_injective O.subtype Subtype.val_injective
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, ← derivative_map,
        map_toSubring]
      exact hrootsInProof_8 b
    have hPolynomialIdentity_9 := aevalEqZero_125 O _ I (P b) hP b (oneLeExpExp b)
    refine ⟨(P b).toSubring O hP, (V b).toSubring O hV, (monic_toSubring _ _ _).2 (hmonImpl b),
      hPolynomialIdentity_9, ?_⟩
    have := congrArg (aeval (f b)) hrel
    rwa [map_add, map_mul, map_mul, hPolynomialIdentity_9, mul_zero, zero_add, map_one] at this
  have hfinite : (f '' s).Finite :=
    ((T.finite_toSet).preimage Subtype.val_injective.injOn).image f
  have htop : Algebra.adjoin O (f '' s) = ⊤ := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_adjoin_coe_preimage, Algebra.map_top,
      AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective O J
  constructor
  · rw [Module.finite_def, ← Algebra.top_toSubmodule, ← htop]
    refine fg_adjoin_of_finite hfinite ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨p, -, hp, oneLeExpExp, -⟩ := hgen b hb
    exact ⟨p, hp, by rwa [← aeval_def]⟩
  · rw [Algebra.formallyUnramified_iff]
    have hD : KaehlerDifferential.D O (Algebra.adjoin O (T : Set R) ⧸ J) = 0 := by
      refine Derivation.ext_of_adjoin_eq_top _ htop ?_
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨p, q, -, oneLeExpExp, hunit⟩ := hgen b hb
      have h := (KaehlerDifferential.D O _).map_aeval p (f b)
      rw [oneLeExpExp, map_zero] at h
      show KaehlerDifferential.D O _ (f b) = 0
      rw [← one_smul (Algebra.adjoin O (T : Set R) ⧸ J) (KaehlerDifferential.D O _ (f b)), ← hunit, mul_smul, ← h, smul_zero]
    have hspanImpl := KaehlerDifferential.span_range_derivation O (Algebra.adjoin O (T : Set R) ⧸ J)
    rw [hD] at hspanImpl
    simp at hspanImpl
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ (⊥ : Submodule (Algebra.adjoin O (T : Set R) ⧸ J) _) := hspanImpl ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule (Algebra.adjoin O (T : Set R) ⧸ J) _) := hspanImpl ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]

end Arithmetic.MilnorWood.MarkedCurves.CharZeroIsHomogeneousCondition
