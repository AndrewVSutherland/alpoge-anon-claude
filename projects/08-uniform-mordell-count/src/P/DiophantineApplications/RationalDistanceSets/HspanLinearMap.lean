module
public import P.DiophantineApplications.CurveFunctionFields.Smooth
public import P.DiophantineApplications.RationalDistanceSets.ValuationEqExp

@[expose] public section

noncomputable section

namespace Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory

open IsDedekindDomain WithZero Polynomial IntermediateField
open IntermediateField.algebraAdjoinAdjoin Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory.NumberFieldSupportCondition_3

section Adjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}

private theorem isPrincipalIdealRingAdjoin : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
  refine IsPrincipalIdealRing.of_surjective
    (aeval (R := k) (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t})) ?_
  rintro ⟨a, ha⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := ha
  exact ⟨p, Subtype.ext (by simp)⟩

private theorem aevalEqA_4 {a : K} (ha : a ∈ Algebra.adjoin k {t}) :
    ∃ p : k[X], aeval t p = a := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  exact ha

private theorem algebraMapEqAeval_36 (p : k[X]) (ha : aeval t p ∈ Algebra.adjoin k {t}) :
    algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K) ⟨aeval t p, ha⟩ =
      aeval (algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K)
        ⟨t, Algebra.self_mem_adjoin_singleton k t⟩) p := by
  apply Subtype.val_injective
  change aeval t p = algebraMap (integralClosure (Algebra.adjoin k {t}) K) K (aeval _ p)
  rw [← aeval_algebraMap_apply]
  rfl

private theorem monicMemI_2 {q : k[X]} (hq : q ≠ 0)
    (I : Ideal (integralClosure (Algebra.adjoin k {t}) K))
    (hI : aeval (algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K)
      ⟨t, Algebra.self_mem_adjoin_singleton k t⟩) q ∈ I)
    (w : integralClosure (Algebra.adjoin k {t}) K) :
    ∃ g : k[X], g.Monic ∧ aeval w g ∈ I := by
  let ψ := Ideal.Quotient.mkₐ k I
  have hT : IsIntegral k (ψ (algebraMap (Algebra.adjoin k {t})
      (integralClosure (Algebra.adjoin k {t}) K) ⟨t, Algebra.self_mem_adjoin_singleton k t⟩)) := by
    refine IsAlgebraic.isIntegral ⟨q, hq, ?_⟩
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hI
  let R' := Algebra.adjoin k {ψ (algebraMap (Algebra.adjoin k {t})
      (integralClosure (Algebra.adjoin k {t}) K) ⟨t, Algebra.self_mem_adjoin_singleton k t⟩)}
  have : Algebra.IsIntegral k R' := Algebra.IsIntegral.adjoin (by simpa using hT)
  have hmem : ∀ a : Algebra.adjoin k {t},
      ψ (IsScalarTower.toAlgHom k _ (integralClosure (Algebra.adjoin k {t}) K) a) ∈ R' := by
    rintro ⟨a, ha⟩
    obtain ⟨p, hp⟩ := aevalEqA_4 ha
    subst hp
    have h1 := algebraMapEqAeval_36 p ha
    rw [IsScalarTower.coe_toAlgHom', h1, ← Polynomial.aeval_algHom_apply (f := ψ)]
    exact aeval_mem_adjoin_singleton k _
  let φ := (ψ.comp (IsScalarTower.toAlgHom k _ _)).codRestrict R' hmem
  have hw : IsIntegral R' (ψ w) := by
    obtain ⟨h, hmonImpl, hh⟩ := (w.2 : IsIntegral (Algebra.adjoin k {t}) (w : K))
    refine ⟨h.map φ.toRingHom, hmonImpl.map _, ?_⟩
    rw [eval₂_map]
    have h2 : (algebraMap R' _).comp φ.toRingHom = ψ.toRingHom.comp (algebraMap _ _) := by
      ext a; rfl
    have h0 : eval₂ (algebraMap _ (integralClosure (Algebra.adjoin k {t}) K)) w h = 0 := by
      apply Subtype.val_injective
      change (algebraMap (integralClosure (Algebra.adjoin k {t}) K) K)
          (eval₂ (algebraMap _ _) w h) =
        (algebraMap (integralClosure (Algebra.adjoin k {t}) K) K) 0
      rw [Polynomial.hom_eval₂, map_zero, ← IsScalarTower.algebraMap_eq]
      exact hh
    rw [h2]
    change eval₂ (ψ.toRingHom.comp (algebraMap _ _)) (ψ.toRingHom w) h = 0
    rw [← Polynomial.hom_eval₂, h0, map_zero]
  obtain ⟨g, hg, hEvalEqZero⟩ := isIntegral_trans (R := k) _ hw
  refine ⟨g, hg, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k,
    ← Polynomial.aeval_algHom_apply]
  exact hEvalEqZero

private theorem aevalNotMemP_3 [CharZero k] (ht : Transcendental k t) {q : k[X]}
    (p : Ideal (Algebra.adjoin k {t})) (hp : p ≠ ⊤) (hp0 : p ≠ ⊥)
    (hq : Ideal.span {⟨aeval t q, aeval_mem_adjoin_singleton k t⟩} = p) :
    (⟨aeval t (derivative q), aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}) ∉ p := by
  intro hmem
  rw [← hq, Ideal.mem_span_singleton'] at hmem
  obtain ⟨⟨r, hr⟩, hrq⟩ := hmem
  obtain ⟨tendstoGtAtTop, rfl⟩ := aevalEqA_4 hr
  have h1 : derivative q = tendstoGtAtTop * q := by
    apply transcendental_iff_injective.1 ht
    have := congrArg Subtype.val hrq
    simp only [MulMemClass.coe_mul] at this
    rw [map_mul, this]
  by_cases hq0Impl : q.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hq0Impl] at hq
    by_cases hc : q.coeff 0 = 0
    · apply hp0
      rw [← hq, hc, map_zero, Ideal.span_singleton_eq_bot]
      exact Subtype.ext (map_zero _)
    · apply hp
      rw [← hq, Ideal.span_singleton_eq_top]
      have : (⟨aeval t (C (q.coeff 0)), aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}) =
          algebraMap k _ (q.coeff 0) := Subtype.ext (by simp)
      rw [this]
      exact (IsUnit.mk0 _ hc).map _
  · have hqz : q ≠ 0 := fun h => hq0Impl (by simp [h])
    have hlt := natDegree_derivative_lt hq0Impl
    by_cases hr0 : tendstoGtAtTop = 0
    · rw [hr0, zero_mul] at h1
      exact hq0Impl (derivative_eq_zero.1 h1)
    · rw [h1, natDegree_mul hr0 hqz] at hlt
      omega

private theorem valuationLeOne_65
    [IsDedekindDomain (integralClosure (Algebra.adjoin k {t}) K)]
    [IsFractionRing (integralClosure (Algebra.adjoin k {t}) K) K]
    (P : HeightOneSpectrum (integralClosure (Algebra.adjoin k {t}) K)) (a : Algebra.adjoin k {t}) :
    P.valuation K (a : K) ≤ 1 := by
  rw [show (a : K) = algebraMap (integralClosure (Algebra.adjoin k {t}) K) K
    (algebraMap (Algebra.adjoin k {t}) _ a) from rfl]
  exact P.valuation_le_one _

private theorem valuationEqExp_9 [CharZero k] (ht : Transcendental k t)
    [IsDedekindDomain (integralClosure (Algebra.adjoin k {t}) K)]
    [IsFractionRing (integralClosure (Algebra.adjoin k {t}) K) K]
    [Module.Finite (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K)]
    (δ : Derivation k K K) (hOneIdentity_18 : δ t = 1)
    (P : HeightOneSpectrum (integralClosure (Algebra.adjoin k {t}) K))
    {α : Algebra.adjoin k {t}} {e : ℕ}
    (hα : Ideal.span {α} = P.asIdeal.comap (algebraMap _ _))
    (he : P.intValuation (algebraMap _ _ α) = exp (-(e : ℤ))) :
    (∀ u, P.valuation K u ≤ 1 → P.valuation K (δ u) ≤ exp ((e : ℤ) - 1)) ∧
      ∃ π : K, P.valuation K π ≤ 1 ∧ P.valuation K (δ π) = exp ((e : ℤ) - 1) := by
  set v := P.valuation K
  have hMvPolynomialDistinct : ∀ a : Algebra.adjoin k {t}, ∃ a' : Algebra.adjoin k {t}, δ (a : K) = a' := by
    rintro ⟨a, ha⟩
    obtain ⟨p, rfl⟩ := aevalEqA_4 ha
    exact ⟨⟨aeval t (derivative p), aeval_mem_adjoin_singleton k t⟩, by
      simp [Derivation.map_aeval, hOneIdentity_18]⟩
  have hk : ∀ c : k, v (algebraMap k K c) ≤ 1 := fun c => by
    rw [IsScalarTower.algebraMap_apply k (integralClosure (Algebra.adjoin k {t}) K) K]
    exact P.valuation_le_one _
  have hM : ∃ M, ∀ b, v (δ (algebraMap (integralClosure (Algebra.adjoin k {t}) K) K b)) ≤ M := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Algebra.adjoin k {t})
      (M := integralClosure (Algebra.adjoin k {t}) K)
    refine ⟨max 1 (S.sup fun g => v (δ (algebraMap _ K g))), fun b => ?_⟩
    have hb : b ∈ Submodule.span (Algebra.adjoin k {t}) (S : Set _) := hS ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      exact le_max_of_le_right (Finset.le_sup (f := fun g => v (δ (algebraMap _ K g))) hx)
    | zero => rw [map_zero, map_zero, map_zero]; exact zero_le
    | add x y _ _ hx hy => rw [map_add, map_add]; exact (v.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul]
      obtain ⟨a', ha'⟩ := hMvPolynomialDistinct a
      refine (v.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact (mul_le_of_le_one_left' (valuationLeOne_65 P a)).trans hx
      · rw [map_mul]
        refine (mul_le_of_le_one_left' (P.valuation_le_one x)).trans ?_
        change v (δ (a : K)) ≤ _
        rw [ha']
        exact (valuationLeOne_65 P a').trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hM
  obtain ⟨q, hq⟩ := aevalEqA_4 α.2
  have hAlgebraMapEqBy_17 : algebraMap _ (integralClosure (Algebra.adjoin k {t}) K) α ∈ P.asIdeal := by
    have : α ∈ P.asIdeal.comap (algebraMap _ _) := hα ▸ Ideal.mem_span_singleton_self α
    exact this
  have hαq : α = ⟨aeval t q, aeval_mem_adjoin_singleton k t⟩ := Subtype.ext hq.symm
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at he
    exact exp_ne_zero he.symm
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    exact hα0 (Subtype.ext (by rw [← hq, map_zero]; rfl))
  have hres : ∀ b, ∃ g : k[X], g ≠ 0 ∧
      v (aeval (algebraMap (integralClosure (Algebra.adjoin k {t}) K) K b) g) < 1 := by
    intro b
    obtain ⟨g, hg, hgb⟩ := monicMemI_2 hq0Impl P.asIdeal (by
      rw [← algebraMapEqAeval_36 q (aeval_mem_adjoin_singleton k t), ← hαq]
      exact hAlgebraMapEqBy_17) b
    refine ⟨g, hg.ne_zero, ?_⟩
    rw [aeval_algebraMap_apply, P.valuation_of_algebraMap]
    exact (P.intValuation_lt_one_iff_mem _).2 hgb
  have he0 := ePosInProof_4 P hα he
  have hp : P.asIdeal.comap (algebraMap (Algebra.adjoin k {t}) _) ≠ ⊤ :=
    Ideal.comap_ne_top _ P.isPrime.ne_top
  have hp0 : P.asIdeal.comap (algebraMap (Algebra.adjoin k {t}) _) ≠ ⊥ := by
    rw [← hα]; simpa using hα0
  have valuationInProof_99 : v (δ (α : K)) = 1 := by
    rw [← hq, Derivation.map_aeval, hOneIdentity_18, smul_eq_mul, mul_one]
    have hnm := aevalNotMemP_3 ht _ hp hp0 (by rw [← hαq]; exact hα)
    rw [Ideal.mem_comap] at hnm
    have h1 := valuationEqOne_70 (L := K) P hnm
    rw [← IsScalarTower.algebraMap_apply] at h1
    exact h1
  have hValuationEqExp : v (α : K) = exp (-(e : ℤ)) := by
    rw [show (α : K) = algebraMap (integralClosure (Algebra.adjoin k {t}) K) K
      (algebraMap _ _ α) from rfl, P.valuation_of_algebraMap, he]
  exact valuationEqExp_5 P δ hk hres hM he0 hValuationEqExp valuationInProof_99

private theorem isIntegralIffFractionalIdeal [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
    [IsDedekindDomain (Algebra.adjoin k {t})]
    [IsDedekindDomain (integralClosure (Algebra.adjoin k {t}) K)]
    [IsFractionRing (integralClosure (Algebra.adjoin k {t}) K) K] (s : K) :
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
        (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}) ↔
      s ∈ FractionalIdeal.dual (Algebra.adjoin k {t}) k⟮t⟯
        (1 : FractionalIdeal (nonZeroDivisors (integralClosure (Algebra.adjoin k {t}) K)) K) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  constructor
  · intro h a ha
    obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    rw [Algebra.traceForm_apply]
    exact ⟨⟨_, h _ b.2⟩, rfl⟩
  · intro h f hf
    obtain ⟨a, ha⟩ := h (algebraMap (integralClosure (Algebra.adjoin k {t}) K) K ⟨f, hf⟩)
      ((FractionalIdeal.mem_one_iff _).2 ⟨_, rfl⟩)
    rw [Algebra.traceForm_apply] at ha
    rw [show Algebra.trace k⟮t⟯ K (s * f) = algebraMap _ _ a from ha.symm]
    exact a.2

end Adjoin

theorem hspanLinearMap : Corollaries.Curves.NumberFieldIsIntegralCondition := by
  intro k K _ _ _ _ t s ht hfin
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := isPrincipalIdealRingAdjoin
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k {t}) K) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k {t}) k⟮t⟯ K
  have : IsFractionRing (integralClosure (Algebra.adjoin k {t}) K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin k {t}) k⟮t⟯ K _
  have : Module.Finite (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K) :=
    IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ K _
  have hchar : ∀ P : HeightOneSpectrum (integralClosure (Algebra.adjoin k {t}) K),
      CharZero (Algebra.adjoin k {t} ⧸ P.asIdeal.comap
        (algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K))) :=
    fun P => by
      have : Nontrivial (Algebra.adjoin k {t} ⧸ P.asIdeal.comap
          (algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K))) :=
        Ideal.Quotient.nontrivial_iff.2 (Ideal.comap_ne_top _ P.isPrime.ne_top)
      exact charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨δ, hOneIdentity_18, hD⟩ := kaehlerDifferentialIdentity_2 k K t ht
  rw [isIntegralIffFractionalIdeal, fractionalIdealIffHeightOne hchar]
  constructor
  · intro hL P α e hα he
    obtain ⟨hbound, -⟩ := valuationEqExp_9 ht δ hOneIdentity_18 P hα he
    set v := P.valuation K
    have hValuationIdentity_9 : ∀ c : k, algebraMap k K c ∈ v.valuationSubring := fun c => by
      rw [Valuation.mem_valuationSubring_iff,
        IsScalarTower.algebraMap_apply k (integralClosure (Algebra.adjoin k {t}) K) K]
      exact P.valuation_le_one _
    have hOMembership_3 : t ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff]
      exact valuationLeOne_65 P ⟨t, Algebra.self_mem_adjoin_singleton k t⟩
    have h := hL _ hValuationIdentity_9 hOMembership_3
    have key : ∀ ω ∈ Submodule.span k {r | ∃ c ∈ v.valuationSubring, ∃ u ∈ v.valuationSubring,
        r = c • KaehlerDifferential.D k K u},
        v (δ.liftKaehlerDifferential ω) ≤ exp ((e : ℤ) - 1) := by
      intro ω hω
      induction hω using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, u, hu, rfl⟩ := hx
        rw [Valuation.mem_valuationSubring_iff] at hc hu
        rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_left' hc).trans (hbound u hu)
      | zero => rw [map_zero, map_zero]; exact zero_le
      | add x y _ _ hx hy => rw [map_add]; exact (v.map_add _ _).trans (max_le hx hy)
      | smul a x _ hx =>
        rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
        refine (mul_le_of_le_one_left' ?_).trans hx
        rw [IsScalarTower.algebraMap_apply k (integralClosure (Algebra.adjoin k {t}) K) K]
        exact P.valuation_le_one _
    have := key _ h
    rwa [map_smul, Derivation.liftKaehlerDifferential_comp_D, hOneIdentity_18, smul_eq_mul, mul_one] at this
  · intro hR O hValuationIdentity_9 hOMembership_3
    have hAO : ∀ a : Algebra.adjoin k {t}, (a : K) ∈ O := by
      rintro ⟨a, ha⟩
      obtain ⟨p, rfl⟩ := aevalEqA_4 ha
      change aeval t p ∈ O
      clear ha
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | monomial n c =>
        rw [aeval_monomial]
        exact mul_mem (hValuationIdentity_9 c) (pow_mem hOMembership_3 n)
    have hint : O.valuation.Integers O := ⟨Subtype.val_injective, fun x => O.valuation_le_one x,
      fun r hr => ⟨⟨r, (O.valuation_le_one_iff r).1 hr⟩, rfl⟩⟩
    have hBSubsetO : ∀ b : integralClosure (Algebra.adjoin k {t}) K,
        algebraMap (integralClosure (Algebra.adjoin k {t}) K) K b ∈ O := by
      intro b
      obtain ⟨h, hmonImpl, hh⟩ := (b.2 : IsIntegral (Algebra.adjoin k {t}) (b : K))
      let φ : Algebra.adjoin k {t} →+* O :=
        { toFun := fun a => ⟨a, hAO a⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hbO : IsIntegral O (b : K) := ⟨h.map φ, hmonImpl.map φ, by rw [eval₂_map]; exact hh⟩
      exact (O.valuation_le_one_iff _).1 (hint.mem_of_integral hbO)
    rcases cMemO_2 O hBSubsetO with hallImpl | ⟨P, hP⟩
    · exact Submodule.subset_span ⟨s, hallImpl s, t, hOMembership_3, rfl⟩
    · obtain ⟨α, e, hα, he⟩ :=
        ringHomLeIdeal (A := Algebra.adjoin k {t}) (F := k⟮t⟯) (L := K) P
      obtain ⟨-, π, primrecSuccPolynomial, hRangeIdentity_12⟩ := valuationEqExp_9 ht δ hOneIdentity_18 P hα he
      have hs := hR P α e hα he
      have hIntegralClosure_4 : δ π ≠ 0 := by
        intro h0; rw [h0, map_zero] at hRangeIdentity_12; exact exp_ne_zero hRangeIdentity_12.symm
      refine Submodule.subset_span ⟨s / δ π, hP _ ?_, π, hP _ primrecSuccPolynomial, ?_⟩
      · rw [map_div₀, hRangeIdentity_12]; exact (div_le_one₀ exp_pos).2 hs
      · rw [hD π, smul_smul, div_mul_cancel₀ _ hIntegralClosure_4]

end Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
