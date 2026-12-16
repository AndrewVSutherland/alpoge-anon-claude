import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace letIField

variable {E K : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K]

theorem yMemAlgebraMap {y : K} (hy : IsAlgebraic AlgebraicClosureCarrier y) : y ∈ (algebraMap AlgebraicClosureCarrier K).range := by
  have hi := hy.isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  have := IsAlgClosed.degree_eq_one_of_irreducible AlgebraicClosureCarrier (minpoly.irreducible hi)
  exact Polynomial.natDegree_eq_of_degree_eq_some this

section
variable (C : SmoothCurve E)

theorem smoothCurve_3 (hS : Scheme.CMFieldPropertiesCentreSmoothCurve) {t : C.field} (ht : Transcendental E t) :
    SmoothCurve.CoeffSubfieldCondition E t := by
  have logHeightInProof_9 := (hS.uniformMordellCountSharpEqRoot E C).1
  have hsep := hS.mvPolynomialInProof_17 E C.field logHeightInProof_9.1
  have := hsep.1 t ht
  exact ⟨ht, inferInstance⟩

theorem bijectiveGtSmoothCurve (hS : Scheme.CMFieldPropertiesCentreSmoothCurve) {t : C.field} (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field =>
      s • SmoothCurve.power E m (KaehlerDifferential.D E C.field t) :=
  (hS.powers E C.field (hS.uniformMordellCountSharpEqRoot E C).1.1 t m (smoothCurve_3 C hS ht)).1

theorem smoothCurveIdentity_2 (hS : Scheme.CMFieldPropertiesCentreSmoothCurve) {t : C.field} (ht : Transcendental E t) (m : ℕ) (c : C.field) :
    SmoothCurve.power E m (c • KaehlerDifferential.D E C.field t) =
      c ^ m • SmoothCurve.power E m (KaehlerDifferential.D E C.field t) := by
  have := (hS.powers E C.field (hS.uniformMordellCountSharpEqRoot E C).1.1 t m (smoothCurve_3 C hS ht)).2 (fun _ => c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem isAlgebraicInProof_53 : Algebra.IsAlgebraic E AlgebraicClosureCarrier := Algebra.IsAlgebraic.tower_top (K := ℚ) E

theorem cNeAlgebraMap_2 [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
    [IsScalarTower E AlgebraicClosureCarrier K]
    (hS : Scheme.CMFieldPropertiesCentreSmoothCurve) (a : AlgebraicClosureCarrier) (h : algebraMap AlgebraicClosureCarrier K a ∈ Set.range (algebraMap C.field K)) :
    ∃ c : E, up c = a := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : IsAlgebraic E (algebraMap AlgebraicClosureCarrier K a) := ((isAlgebraicInProof_53 (E := E)).isAlgebraic a).algebraMap
  rw [← hφ] at h1
  have h2 : IsAlgebraic E φ := (isAlgebraic_algebraMap_iff (algebraMap C.field K).injective).1 h1
  obtain ⟨c, hc⟩ := (hS.uniformMordellCountSharpEqRoot E C).1.2 φ h2
  refine ⟨c, (algebraMap AlgebraicClosureCarrier K).injective ?_⟩
  rw [← hφ, ← hc, ← IsScalarTower.algebraMap_apply E AlgebraicClosureCarrier K,
    ← IsScalarTower.algebraMap_apply E C.field K]

end

section
variable (C : SmoothCurve E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E AlgebraicClosureCarrier K]

theorem transcendentalAlgebraMap_2 (X : Frame AlgebraicClosureCarrier K) {t : C.field} (ht : algebraMap C.field K t = X.x) :
    Transcendental E t := by
  intro halg
  have h1 : IsAlgebraic E (algebraMap C.field K t) := halg.algebraMap
  have h2 : IsAlgebraic AlgebraicClosureCarrier X.x := ht ▸ h1.tower_top AlgebraicClosureCarrier
  obtain ⟨c, hc⟩ := yMemAlgebraMap h2
  have := X.hD
  rw [← hc, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem algebraMapIdentity_122 (X : Frame AlgebraicClosureCarrier K) {t : C.field} (ht : algebraMap C.field K t = X.x)
    (d : Derivation E C.field C.field)
    (hd : ∀ u, KaehlerDifferential.D E C.field u = d u • KaehlerDifferential.D E C.field t)
    (a : C.field) : X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
  let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
  have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  rw [hδ, hδ, ht, X.hD, Algebra.smul_def, mul_one] at key
  exact key

theorem algebraMapIdentity_56 {n : ℕ} (a : Fin n → E) (v : Fin n → C.field) :
    algebraMap C.field K (∑ j, a j • v j) = ∑ j, up (a j) • algebraMap C.field K (v j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply E AlgebraicClosureCarrier K,
    ← Algebra.smul_def]

theorem algebraMapMemSubmodule_3 {n : ℕ} (v : Fin n → C.field) (φ : C.field)
    (hφ : φ ∈ Submodule.span E (Set.range v)) :
    algebraMap C.field K φ ∈
      Submodule.span AlgebraicClosureCarrier (Set.range fun i => algebraMap C.field K (v i)) := by
  have : Submodule.span E (Set.range v) ≤
      ((Submodule.span AlgebraicClosureCarrier (Set.range fun i => algebraMap C.field K (v i))).restrictScalars
        E).comap
        (IsScalarTower.toAlgHom E C.field K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact this hφ

theorem withZeroMulIntIdentity_2 (σ : AlgebraicClosureCarrier →+* ℂ) (v : InfinitePlace E) (h : ∀ a : E, ‖σ (up a)‖ = v a) :
    InfinitePlace.mk (σ.comp (algebraMap E AlgebraicClosureCarrier)) = v := by
  ext a
  rw [InfinitePlace.apply]
  exact h a

variable [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]

theorem evalEqZero_8 (hS : Scheme.CMFieldPropertiesCentreSmoothCurve) (schemeInProof_21 : Scheme.NumberFieldSmoothCurveCondition_11) (schemeInProof_20 : Scheme.GroundNumberFieldCondition) (injectiveAlgebraMap_25 : Scheme.AlgebraMapCondition_15)
    (hAlgebraMapMemO : Scheme.SubmoduleSpanCondition_13) (formHeightCoeff : Scheme.NumberFieldSmoothCurveCondition_15) (coeApply : FieldAlgebraMapCondition)
    (hL : SrcSubMembershipConstSrcData C (algebraMap C.field K)) (X : Frame AlgebraicClosureCarrier K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (hm : 0 < m) (h : ℝ) :
    InfinitePlaceMatrixCondition E (Set.range (algebraMap C.field K)) X m h → EtaleCoordinatesPrimesCondition_2 C m h := by
  intro hF n t s γ γ' htrImpl hs hspanImpl hinf hfin hunit
  have hLevelEqSqrtNonneg := transcendentalAlgebraMap_2 C X ht₀
  obtain ⟨d, hdt, hDBound, hreg, -, differentiableOnEqExp⟩ := schemeInProof_21 E C t₀ hLevelEqSqrtNonneg
  have logHeightInProof_9 := (hS.uniformMordellCountSharpEqRoot E C).1
  have hXD := algebraMapIdentity_122 C X ht₀ d hDBound
  have hadj : adjoin AlgebraicClosureCarrier (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := schemeInProof_20 E C.field logHeightInProof_9 K X d hadj hx hXD
  have hMulEqMulAssoc := injectiveAlgebraMap_25 E C.field logHeightInProof_9 K X d hadj hx hXD
  have hInfMemIdentity := hAlgebraMapMemO E C.field logHeightInProof_9 K X d hadj hx hXD
  obtain ⟨c, hc0, hc⟩ := formHeightCoeff E C m t t₀ hm htrImpl hLevelEqSqrtNonneg
  have hbij := bijectiveGtSmoothCurve C hS hLevelEqSqrtNonneg m
  have hmem : ∀ φ,
      φ • SmoothCurve.power E m (KaehlerDifferential.D E C.field t₀) ∈ C.submoduleField_3 ∅ m ↔
      φ ∈ Submodule.span E (Set.range fun i => s i * c) := by
    intro φ
    rw [← hspanImpl, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, hbij.1 ?_⟩
      show (∑ i, a i • (s i * c)) • _ = φ • _
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
  have hsum : ∀ a : Fin n → E, algebraMap C.field K ((∑ j, a j • s j) * c) =
      ∑ j, up (a j) • algebraMap C.field K (s j * c) := by
    intro a
    rw [Finset.sum_mul, ← algebraMapIdentity_56 C a (fun j => s j * c)]
    simp only [smul_mul_assoc]
  have hli : LinearIndependent E fun i => s i * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  refine hF n (fun i => algebraMap C.field K (s i * c)) γ γ'
    ⟨fun i => ⟨_, rfl⟩, ⟨hG.2.2 n _ hli, ?_⟩, fun v => ⟨(hinf v).1, ?_⟩,
      fun v => ⟨(hfin v).1, ?_⟩, hunit⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hMulEqMulAssoc m (s i * c)).1
        ((hreg m (s i * c)).1 ((hmem _).2 (Submodule.subset_span ⟨i, rfl⟩)))
    · rw [(hInfMemIdentity m).1, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact algebraMapMemSubmodule_3 C _ φ ((hmem φ).1 ((hreg m φ).2 hφ))
  · intro i σ hσ
    have h1 := (hinf v).2 i _ (withZeroMulIntIdentity_2 σ v hσ)
    rw [(hc _).2, ← coeApply E K C (algebraMap C.field K) hL σ m, ht₀, hsum] at h1
    exact h1
  · intro i v' V hv' hV
    have h1 := (hfin v).2 i
    rw [(hc _).1] at h1
    obtain ⟨c', hBlowdownMembership, u, hu⟩ := differentiableOnEqExp m _ v.1 h1 (V.comap (algebraMap C.field K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E AlgebraicClosureCarrier K, hV, hv']
      rfl)
    refine ⟨algebraMap C.field K c', hBlowdownMembership, algebraMap C.field K u, ⟨u, rfl⟩, ?_⟩
    rw [hXD u, ← map_div₀, ← map_pow, ← map_mul, ← hu, hsum]

end

section
variable (C : SmoothCurve E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]

theorem evalIdentity_35 (hS : Scheme.CMFieldPropertiesCentreSmoothCurve) (schemeInProof_21 : Scheme.NumberFieldSmoothCurveCondition_11) (schemeInProof_20 : Scheme.GroundNumberFieldCondition) (injectiveAlgebraMap_25 : Scheme.AlgebraMapCondition_15)
    (schemeInProof_24 : Scheme.SubfieldValuationSubringCondition) (coeApply : FieldAlgebraMapCondition) (hPL : NumberFieldPlaceCondition)
    (hL : SrcSubMembershipConstSrcData C (algebraMap C.field K)) (X : Frame AlgebraicClosureCarrier K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (h : ℝ) :
    EtaleCoordinatesPrimesCondition_2 C m h → InfinitePlaceMatrixCondition E (Set.range (algebraMap C.field K)) X m h := by
  intro hV N f γ γ' hF
  have hLevelEqSqrtNonneg := transcendentalAlgebraMap_2 C X ht₀
  obtain ⟨d, hdt, hDBound, hreg, -, -⟩ := schemeInProof_21 E C t₀ hLevelEqSqrtNonneg
  have logHeightInProof_9 := (hS.uniformMordellCountSharpEqRoot E C).1
  have hXD := algebraMapIdentity_122 C X ht₀ d hDBound
  have hadj : adjoin AlgebraicClosureCarrier (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := schemeInProof_20 E C.field logHeightInProof_9 K X d hadj hx hXD
  have hMulEqMulAssoc := injectiveAlgebraMap_25 E C.field logHeightInProof_9 K X d hadj hx hXD
  choose s hs using hF.mem
  obtain rfl : f = fun j => algebraMap C.field K (s j) := funext fun j => (hs j).symm
  have hbij := bijectiveGtSmoothCurve C hS hLevelEqSqrtNonneg m
  have hli : LinearIndependent E s := by
    have h1 : LinearIndependent E (fun j => algebraMap C.field K (s j)) :=
      hF.basis.1.restrict_scalars' E
    exact LinearIndependent.of_comp (IsScalarTower.toAlgHom E C.field K).toLinearMap h1
  refine hV N t₀ s γ γ' hLevelEqSqrtNonneg hli ?_ (fun v => ⟨(hF.inf v).1, ?_⟩) (fun v => ⟨(hF.fin v).1, ?_⟩)
    hF.unit
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hreg m (s i)).2 ((hMulEqMulAssoc m (s i)).2 (hF.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩))
    · intro ω hω
      obtain ⟨φ, rfl⟩ := hbij.2 ω
      have hφ : algebraMap C.field K φ ∈ X.R m 0 := (hMulEqMulAssoc m φ).1 ((hreg m φ).1 hω)
      have hasCompactSupportInProof_6 : φ ∈ Submodule.span E (Set.range s) := by
        by_contra hn
        have h2 := hG.2.2 (N + 1) (Fin.cons φ s) (linearIndependent_finCons.2 ⟨hli, hn⟩)
        rw [Fin.comp_cons] at h2
        exact (linearIndependent_finCons.1 h2).2 (hF.basis.2 ▸ hφ)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hasCompactSupportInProof_6
      show (∑ i, a i • s i) • _ ∈ _
      rw [Finset.sum_smul]
      exact Submodule.sum_mem _ fun i _ => by
        rw [smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i σ hσ
    let _ : Algebra E ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic E AlgebraicClosureCarrier := isAlgebraicInProof_53
    let σ' : AlgebraicClosureCarrier →+* ℂ := (IsAlgClosed.lift (R := E) (S := AlgebraicClosureCarrier) (M := ℂ)).toRingHom
    have hσ' : σ'.comp (algebraMap E AlgebraicClosureCarrier) = σ := by
      ext a
      exact (IsAlgClosed.lift (R := E) (S := AlgebraicClosureCarrier) (M := ℂ)).commutes a
    have h1 := (hF.inf v).2 i σ' (fun a => by
      rw [← hσ, InfinitePlace.apply, ← hσ']
      rfl)
    have h2 := coeApply E K C (algebraMap C.field K) hL σ' m (∑ j, γ v i j • s j) t₀
    rw [hσ', ht₀, algebraMapIdentity_56] at h2
    rw [hS.fieldInProof_3, ← h2]
    exact h1
  · intro i W hW
    obtain ⟨T, hT⟩ := hPL.ext E
    let K' := (algebraMap C.field K).fieldRange
    have hsurj : Function.Surjective (algebraMap C.field K).rangeRestrictField := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
      exact ⟨x, rfl⟩
    let e : C.field ≃+* K' := RingEquiv.ofBijective (algebraMap C.field K).rangeRestrictField
      ⟨(algebraMap C.field K).rangeRestrictField.injective, hsurj⟩
    have he : ∀ x, (e x : K) = algebraMap C.field K x := fun x => rfl
    let W' : ValuationSubring K' := W.comap e.symm.toRingHom
    obtain ⟨V, hVl, hVW⟩ := schemeInProof_24 K K' W' (T.fin v) (by rw [RingHom.coe_fieldRange]; exact hadj)
      (hT.fin v) (fun a ha => by
        obtain ⟨c, rfl⟩ := cNeAlgebraMap_2 C hS a (RingHom.mem_fieldRange.1 ha)
        have : e.symm ⟨algebraMap AlgebraicClosureCarrier K (up c), ha⟩ = algebraMap E C.field c := by
          rw [RingEquiv.symm_apply_eq]
          apply Subtype.ext
          show algebraMap AlgebraicClosureCarrier K (up c) = _
          rw [he]
          exact (IsScalarTower.algebraMap_apply E AlgebraicClosureCarrier K c).symm.trans
            (IsScalarTower.algebraMap_apply E C.field K c)
        rw [ValuationSubring.mem_comap]
        change e.symm _ ∈ W ↔ _
        rw [this, hW, T.evalEqZero_10]
        rfl)
    obtain ⟨c, hcVImpl, u, ⟨u₀, rfl⟩, hu⟩ := (hF.fin v).2 i (T.fin v) V (T.evalEqZero_10 v) hVl
    rw [hXD, ← map_div₀, ← map_pow, ← algebraMapIdentity_56] at hu
    have hLogEqBy_151 : SmoothCurve.power E m ((u₀⁻¹) • KaehlerDifferential.D E C.field u₀) =
        (d u₀ / u₀) ^ m • SmoothCurve.power E m (KaehlerDifferential.D E C.field t₀) := by
      rw [hDBound, smul_smul, smoothCurveIdentity_2 C hS hLevelEqSqrtNonneg, div_eq_inv_mul]
    by_cases hz : (d u₀ / u₀) ^ m = 0
    · rw [hz, map_zero, mul_zero, map_eq_zero] at hu
      refine ⟨0, W.zero_mem, u₀, ?_⟩
      rw [hu, zero_smul, zero_smul]
    · refine ⟨(∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m, ?_, u₀, ?_⟩
      · have hc : algebraMap C.field K ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m) = c := by
          rw [map_div₀, hu, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 hz), mul_one]
        have h3 := (hVW (e ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m))).1 (by rw [he, hc]; exact hcVImpl)
        rw [ValuationSubring.mem_comap] at h3
        simpa using h3
      · rw [hLogEqBy_151, smul_smul, div_mul_cancel₀ _ hz]

end

end letIField

theorem letIField : ArithmeticAbelianHeightsCondition_49 := by
  intro fieldInProof_13 hPL hS schemeInProof_21 schemeInProof_20 injectiveAlgebraMap_25 hAlgebraMapMemO schemeInProof_24 formHeightCoeff coeApply E K _ _ _ _ _ _ C j hL X m h hx hm
  letI : Algebra C.field K := j.toAlgebra
  letI : Algebra E K := ((algebraMap AlgebraicClosureCarrier K).comp (algebraMap E AlgebraicClosureCarrier)).toAlgebra
  have : IsScalarTower E AlgebraicClosureCarrier K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hL.1 a).symm
  obtain ⟨t₀, ht₀⟩ := hx
  exact ⟨letIField.evalIdentity_35 C hS schemeInProof_21 schemeInProof_20 injectiveAlgebraMap_25 schemeInProof_24 coeApply hPL hL X ht₀ m h,
    letIField.evalEqZero_8 C hS schemeInProof_21 schemeInProof_20 injectiveAlgebraMap_25 hAlgebraMapMemO formHeightCoeff coeApply hL X ht₀ m hm h⟩

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
