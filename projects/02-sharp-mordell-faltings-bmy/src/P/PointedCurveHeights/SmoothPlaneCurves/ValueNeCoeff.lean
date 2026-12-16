import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.ValueNeZero

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.NumberFieldMvPolynomialCondition_88
open GenusImpl IsDedekindDomain HeightOneSpectrum


theorem valuationSubringAtPrimeIff {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (t : K) :
    t ∈ valuationSubringAtPrime K v.maximalIdeal ↔ v t ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  rw [adicAbv_def]
  simp only [NNReal.coe_le_one]
  exact (WithZeroMulInt.toNNReal_le_one_iff (one_lt_absNorm_nnreal _)).symm

theorem isUnitIffAlgebraMap {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) : IsUnit t ↔ v (t : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (valuationSubringAtPrimeIff v _).1 u.1.2
    have h2 := (valuationSubringAtPrimeIff v _).1 u.2.2
    have h3 : v ((u.1 : K)) * v ((u.2 : K)) = 1 := by
      rw [← map_mul]
      have : ((u.1 : K)) * (u.2 : K) = 1 := by
        exact_mod_cast congrArg (fun s : valuationSubringAtPrime K v.maximalIdeal => (s : K)) u.val_inv
      rw [this, map_one]
    have h0 : 0 ≤ v ((u.1 : K)) := by positivity
    have h0Impl : 0 ≤ v ((u.2 : K)) := by positivity
    nlinarith
  · intro h
    have ht : (t : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : (t : K)⁻¹ ∈ valuationSubringAtPrime K v.maximalIdeal := by
      rw [valuationSubringAtPrimeIff, map_inv₀, h, inv_one]
    refine ⟨⟨t, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [ht]

theorem isLocalRingIff_2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) :
    t ∈ IsLocalRing.maximalIdeal (valuationSubringAtPrime K v.maximalIdeal) ↔ v (t : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnitIffAlgebraMap]
  have := (valuationSubringAtPrimeIff v _).1 t.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; exact (ne_of_lt h) h'

theorem isDiscreteValuationRingValuation_3 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsDiscreteValuationRing (valuationSubringAtPrime K v.maximalIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.maximalIdeal.ne_bot _

theorem isLocalRingResidueField_2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField (valuationSubringAtPrime K v.maximalIdeal)) :=
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.maximalIdeal.asIdeal
    (valuationSubringAtPrime K v.maximalIdeal)).toEquiv

theorem algebraMapToAlgebra_10 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : SubfieldWittVectorCondition R) (h : FormallyUnramifiedIdealCondition G) :
    FormallyUnramifiedIdealCondition (map f G) := by
  intro L _ _ x y i hx hy h0 hg hh
  let _ : Algebra R L := ((algebraMap S L).comp f).toAlgebra
  have key : ∀ p : SubfieldWittVectorCondition R, aeval x (map f p) = aeval x p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  refine h L x y i hx hy ?_ ?_ ?_
  · rwa [← key]
  · funext j
    have := congrFun hg j
    simp only [evalLeUniv, Pi.zero_apply] at this ⊢
    rwa [pderiv_map, key] at this
  · intro j hj
    have := hh j hj
    simpa only [pderiv_map, key] using this

theorem hahnSeriesCoeffMul_2 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : LowStepFtopData (S : Set K) f)
    (hg : LowStepFtopData (S : Set K) g) : LowStepFtopData (S : Set K) (f * g) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact S.sum_mem fun ijImpl _ => S.mul_mem (hf _) (hg _)

theorem hahnSeriesCoeffAdd {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : LowStepFtopData (S : Set K) f)
    (hg : LowStepFtopData (S : Set K) g) : LowStepFtopData (S : Set K) (f + g) := by
  intro n
  rw [HahnSeries.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem hahnSeries_5 {K : Type} [Field K] (S : Subring K) {μ : K} (hμ : μ ∈ S) :
    LowStepFtopData (S : Set K) (HahnSeries.C μ : K⸨X⸩) := by
  intro n
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact hμ
  · exact S.zero_mem

theorem hahnSeriesDistinct {K : Type} [Field K] (S : Subring K)
    (hS : ∀ r : K, r ∉ S → r⁻¹ ∈ S) {y z : K⸨X⸩} (hy : LowStepFtopData (S : Set K) y)
    (hz : LowStepFtopData (S : Set K) z) (f : K⸨X⸩) (hf : f ∈ Algebra.adjoin K {y, z}) :
    ∃ μ ∈ S, μ ≠ 0 ∧ LowStepFtopData (S : Set K) (HahnSeries.C μ * f) := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨1, S.one_mem, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    rcases hg with rfl | rfl
    · exact hy
    · exact hz
  | algebraMap r =>
    rw [show algebraMap K K⸨X⸩ r = HahnSeries.C r from LaurentSeries.algebraMap_apply _ _]
    by_cases hr : r ∈ S
    · exact ⟨1, S.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact hahnSeries_5 S hr⟩
    · have hr0 : r ≠ 0 := fun h => hr (h ▸ S.zero_mem)
      refine ⟨r⁻¹, hS r hr, inv_ne_zero hr0, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hr0]
      exact hahnSeries_5 S S.one_mem
  | add f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, realInProof_32, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 realInProof_32, ?_⟩
    have : HahnSeries.C (μ * ν) * (f + g) =
        HahnSeries.C ν * (HahnSeries.C μ * f) + HahnSeries.C μ * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact hahnSeriesCoeffAdd S (hahnSeriesCoeffMul_2 S (hahnSeries_5 S hν) hfμ) (hahnSeriesCoeffMul_2 S (hahnSeries_5 S hμ) hgν)
  | mul f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, realInProof_32, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 realInProof_32, ?_⟩
    have : HahnSeries.C (μ * ν) * (f * g) = (HahnSeries.C μ * f) * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact hahnSeriesCoeffMul_2 S hfμ hgν

theorem hahnSeries_6 {K : Type} [Field K] {G : SubfieldWittVectorCondition K} {x : Fin 3 → K} {X : Fin 3 → K⸨X⸩} {ρ : K⸨X⸩}
    (h : AevalCoeffCondition G x X ρ) {b : K} (hb : b ≠ 0) :
    AevalCoeffCondition (C b * G) x X (HahnSeries.C b⁻¹ * ρ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ n, (HahnSeries.C b⁻¹ * ρ).coeff n = b⁻¹ * ρ.coeff n := by
    intro n; rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [map_mul, h1, mul_zero]
  · intro n hn; rw [hc, h3 n hn, mul_zero]
  · rw [hc]; exact (isUnit_iff_ne_zero.2 (inv_ne_zero hb)).mul h4
  · rw [h5]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, evalLeUniv, pderiv_C_mul, map_mul, aeval_C]
    rw [show algebraMap K K⸨X⸩ b = HahnSeries.C b from LaurentSeries.algebraMap_apply _ _]
    rw [mul_comm (HahnSeries.C b⁻¹) ρ, mul_assoc ρ, ← mul_assoc (HahnSeries.C b⁻¹), ← map_mul,
      inv_mul_cancel₀ hb, map_one, one_mul]

theorem valueEqAlgebraMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : SubfieldWittVectorCondition R) : φ (valueImpl Δ G) = valueImpl Δ (map φ G) := by
  simp only [valueImpl, coeff_map]
  exact MvPolynomial.comp_aeval_apply _ φ.toIntAlgHom Δ

theorem isSmoothForm_3 {K L' : Type} [Field K] [Field L'] (φ : K →+* L') {G : SubfieldWittVectorCondition K}
    (hs : IsSmoothFormImpl G) {a : K} (ha : a ≠ 0) : IsSmoothFormImpl (map φ (C a * G)) := by
  intro L _ ρ x h1 h2
  have hρ : ρ (φ a) ≠ 0 := by simp [ha]
  apply hs L (ρ.comp φ) x
  · rw [eval₂_map, eval₂_mul, eval₂_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left hρ
  · intro i
    have := h2 i
    rw [pderiv_map, eval₂_map, pderiv_C_mul, eval₂_mul, eval₂_C] at this
    exact (mul_eq_zero.1 this).resolve_left hρ

theorem arithmeticInProof_342 {K : Type} [Field K] {S T : Set K} {f : K⸨X⸩} (hf : LowStepFtopData S f) (h : S ⊆ T) : LowStepFtopData T f :=
  fun n => h (hf n)

theorem valueNeCoeff {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : IsHomogeneousSupportCondition δ Δ)
    (gIdentity_8 : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (fs : IsDomainIsDiscreteValuationRing) (measureTor : ValuationSubringTranscendentalPair)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (hvImpl : v ∈ CoversAndRothBounds.aevalEqZero_3 E {w})
    (G : SubfieldWittVectorCondition F) (hG : G.IsHomogeneous δ) (hs : IsSmoothFormImpl G) (a : F) (ha : ∀ m, w (a * G.coeff m) ≤ 1)
    (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (hb : AevalCoeffCondition (map (algebraMap F E) G) x X' ρ') (hc : c ≠ 0)
    (hcXImpl : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hy : LowStepFtopData {t | v t ≤ 1} y)
    (hz : LowStepFtopData {t | v t ≤ 1} z) :
    ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a)) ^ 2 *
        v (algebraMap F E (valueImpl Δ (C a * G))) ≤ 1 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → valueImpl Δ (C a * G) ≠ s * t) →
        (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) ≤ 1) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    simp
  have := isDiscreteValuationRingValuation_3 v
  have := isDiscreteValuationRingValuation_3 w
  have := isLocalRingResidueField_2 w
  set valuationSubringInProof_14 := valuationSubringAtPrime F w.maximalIdeal
  set subringMvPolynomial_3 := valuationSubringAtPrime E v.maximalIdeal
  have hle : ∀ t : F, v (algebraMap F E t) ≤ 1 ↔ w t ≤ 1 := fun t => ((gIdentity_8.2.2.1 F E).2.2 w v hvImpl t).1
  have heq1 : ∀ t : F, v (algebraMap F E t) = 1 ↔ w t = 1 := fun t => ((gIdentity_8.2.2.1 F E).2.2 w v hvImpl t).2
  let ι : valuationSubringInProof_14 →+* subringMvPolynomial_3 := ((algebraMap F E).comp valuationSubringInProof_14.subtype).codRestrict subringMvPolynomial_3
    (fun t => (valuationSubringAtPrimeIff v _).2 ((hle t).2 ((valuationSubringAtPrimeIff w _).1 t.2)))
  have hι : ∀ t : valuationSubringInProof_14, ((ι t : subringMvPolynomial_3) : E) = algebraMap F E t := fun t => rfl
  have : IsLocalHom ι := ⟨fun t ht => by
    rw [isUnitIffAlgebraMap v, hι] at ht
    rw [isUnitIffAlgebraMap w]
    exact (heq1 _).1 ht⟩
  have hcoefImpl : ∀ m, (C a * G).coeff m ∈ valuationSubringInProof_14 := fun m => by
    rw [coeff_C_mul, valuationSubringAtPrimeIff]; exact ha m
  let EvalBallCondition : SubfieldWittVectorCondition valuationSubringInProof_14 := ∑ m ∈ (C a * G).support, monomial m (⟨(C a * G).coeff m, hcoefImpl m⟩ : valuationSubringInProof_14)
  have hCoeffIdentity_79 : ∀ m, ((EvalBallCondition.coeff m : valuationSubringInProof_14) : F) = (C a * G).coeff m := fun m => by
    simp only [EvalBallCondition, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff] at h
      simp [h]
  have submoduleInProof_679 : map (algebraMap valuationSubringInProof_14 F) EvalBallCondition = C a * G := by
    ext m; rw [coeff_map]; exact hCoeffIdentity_79 m
  have inclInProof_2 : (C a * G).IsHomogeneous δ := by simpa using (isHomogeneous_C (Fin 3) a).mul hG
  have hIsHomogeneousEqBy_2 : EvalBallCondition.IsHomogeneous δ := by
    intro m hm
    exact inclInProof_2 (fun h0 => hm (Subtype.ext (by rw [hCoeffIdentity_79, h0]; rfl)))
  have hAlgebraMapIdentity_178 : map (algebraMap subringMvPolynomial_3 E) (map ι EvalBallCondition) = map (algebraMap F E) (C a * G) := by
    rw [map_map, ← submoduleInProof_679, map_map]; rfl
  have hvalImpl : algebraMap subringMvPolynomial_3 E (valueImpl Δ (map ι EvalBallCondition)) = algebraMap F E (valueImpl Δ (C a * G)) := by
    rw [valueEqAlgebraMap, hAlgebraMapIdentity_178, ← valueEqAlgebraMap]
  have insertInProof_7 : IsSmoothFormImpl (map (algebraMap F E) (C a * G)) := isSmoothForm_3 _ hs ha0
  have hValuationIdentity_16 : (map (algebraMap F E) (C a * G)).IsHomogeneous δ := inclInProof_2.map _
  have hNeInProof : valueImpl Δ (map ι EvalBallCondition) ≠ 0 := by
    intro h0
    have h1 := hvalImpl
    rw [h0, map_zero, valueEqAlgebraMap] at h1
    exact NatCastSumXMulPderivTheory.valueNeZero_188 (by omega) hΔ _ hValuationIdentity_16 insertInProof_7 h1.symm
  have haE : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha0
  have hbrImpl : AevalCoeffCondition (map (algebraMap subringMvPolynomial_3 E) (map ι EvalBallCondition)) x X'
      (HahnSeries.C (algebraMap F E a)⁻¹ * ρ') := by
    rw [hAlgebraMapIdentity_178, map_mul, map_C]; exact hahnSeries_6 hb haE
  have hToSubringIdentity : ∀ r : E, r ∉ subringMvPolynomial_3.toSubring → r⁻¹ ∈ subringMvPolynomial_3.toSubring :=
    fun r hr => (subringMvPolynomial_3.mem_or_inv_mem r).resolve_left hr
  have hsub : {t : E | v t ≤ 1} ⊆ (subringMvPolynomial_3.toSubring : Set E) := fun t ht => (valuationSubringAtPrimeIff v t).2 ht
  choose μ hμ hμ0 hAevalEqCol using fun j => hahnSeriesDistinct subringMvPolynomial_3.toSubring hToSubringIdentity (arithmeticInProof_342 hy hsub)
    (arithmeticInProof_342 hz hsub) _ (hcXImpl j)
  have hrange : (subringMvPolynomial_3.toSubring : Set E) ⊆ ((algebraMap subringMvPolynomial_3 E).range : Set E) := fun t ht => ⟨⟨t, ht⟩, rfl⟩
  have hW : ∀ j, LowStepFtopData ((algebraMap subringMvPolynomial_3 E).range : Set E) (HahnSeries.C (∏ k, μ k) * c * X' j) := by
    intro j
    refine arithmeticInProof_342 ?_ hrange
    have : HahnSeries.C (∏ k, μ k) * c * X' j =
        HahnSeries.C (∏ k ∈ Finset.univ.erase j, μ k) * (HahnSeries.C (μ j) * (c * X' j)) := by
      rw [← Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ j), map_mul]; ring
    rw [this]
    exact hahnSeriesCoeffMul_2 _ (hahnSeries_5 _ (subringMvPolynomial_3.toSubring.prod_mem fun k _ => hμ k)) (hAevalEqCol j)
  have hcImpl : HahnSeries.C (∏ k, μ k) * c ≠ 0 :=
    mul_ne_zero (by simp [Finset.prod_ne_zero_iff, hμ0]) hc
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  have key := fs δ Δ hδ hΔ subringMvPolynomial_3 E (map ι EvalBallCondition) x X' (HahnSeries.C (algebraMap F E a)⁻¹ * ρ')
    (HahnSeries.C (∏ k, μ k) * c) i (hIsHomogeneousEqBy_2.map ι) hNeInProof hx hbrImpl hcImpl hW
  have hR : ∀ t, t ∈ (algebraMap subringMvPolynomial_3 E).range → v t ≤ 1 := by
    rintro t ⟨s, rfl⟩; exact (valuationSubringAtPrimeIff v _).1 s.2
  have hHahnSeriesEqAlgebraMap : (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0 = (algebraMap F E a)⁻¹ * ρ'.coeff 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hform : v (x i ^ (δ - 3) * (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0) =
      (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) := by
    rw [hHahnSeriesEqAlgebraMap, map_mul, map_pow, map_mul, map_inv₀, ← hi]; ring
  refine ⟨?_, fun hAevalGtElim_2 => ?_⟩
  · have h1 := hR _ key.1
    rwa [hvalImpl, map_mul, map_pow, hform] at h1
  · have hContDiffEqContDiffId : valueImpl Δ EvalBallCondition ∉ IsLocalRing.maximalIdeal valuationSubringInProof_14 ^ 2 := by
      intro hm
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible valuationSubringInProof_14
      have hIsLocalRingEqMaximalIdealEq : ϖ ∈ IsLocalRing.maximalIdeal valuationSubringInProof_14 := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
      obtain ⟨u, hu⟩ := hm
      have hIsLocalRingEqIdeal_2 : ϖ * u ∈ IsLocalRing.maximalIdeal valuationSubringInProof_14 := Ideal.mul_mem_right _ _ hIsLocalRingEqMaximalIdealEq
      apply hAevalGtElim_2 (ϖ : F) ((ϖ * u : valuationSubringInProof_14) : F) ((isLocalRingIff_2 w _).1 hIsLocalRingEqMaximalIdealEq)
        ((isLocalRingIff_2 w _).1 hIsLocalRingEqIdeal_2)
      have h2 : algebraMap valuationSubringInProof_14 F (valueImpl Δ EvalBallCondition) = valueImpl Δ (C a * G) := by rw [valueEqAlgebraMap, submoduleInProof_679]
      rw [← h2, ← hu]
      show (algebraMap valuationSubringInProof_14 F) (u * ϖ ^ 2) = algebraMap valuationSubringInProof_14 F ϖ * algebraMap valuationSubringInProof_14 F (ϖ * u)
      rw [map_mul, map_mul, map_pow]
      ring
    have isLocalRingResidue_6 := measureTor δ Δ hδ hΔ valuationSubringInProof_14 EvalBallCondition hIsHomogeneousEqBy_2 hContDiffEqContDiffId
    have hIsLocalRingEqBy_3 : FormallyUnramifiedIdealCondition (map (IsLocalRing.residue subringMvPolynomial_3) (map ι EvalBallCondition)) := by
      rw [map_map, ← IsLocalRing.ResidueField.map_comp_residue, ← map_map]
      exact algebraMapToAlgebra_10 _ _ isLocalRingResidue_6
    have h1 := hR _ (key.2 hIsLocalRingEqBy_3)
    rwa [hform] at h1

end Arithmetic.MilnorWood.PlaneCurves.NumberFieldMvPolynomialCondition_88
