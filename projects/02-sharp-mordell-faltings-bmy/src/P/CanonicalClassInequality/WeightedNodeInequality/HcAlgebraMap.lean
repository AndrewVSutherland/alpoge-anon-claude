import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical

namespace UltrafilterTendstoAtTopRepData

section Span

variable {R K M : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]
  [IsScalarTower R K M]

theorem submoduleIdentity_211 (c : K) (S : Set M) :
    Submodule.span R ((c • ·) '' S) =
      (Submodule.span R S).map (DistribSMul.toLinearMap R M c) := by
  rw [← Submodule.span_image]
  rfl

theorem submoduleIff_39 {c : K} (hc : c ≠ 0) (S : Set M) (w : M) :
    w ∈ Submodule.span R ((c • ·) '' S) ↔ c⁻¹ • w ∈ Submodule.span R S := by
  rw [submoduleIdentity_211, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [inv_smul_smul₀ hc] using hy
  · intro h
    exact ⟨_, h, by simp [smul_inv_smul₀ hc]⟩

end Span

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem supIdentity_4 {ι : Type} {V : ValuationSubring F} (s : Finset ι) (a : V.ValueGroup) (f : ι → V.ValueGroup) :
    (s.sup fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    exact (Monotone.map_sup (f := (a * ·)) (fun _ _ h => mul_le_mul_right h a) _ _).symm

theorem algebraMapEqC {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 :=
  (V.valuation_eq_one_iff ⟨_, hV c⟩).1
    (IsUnit.of_mul_eq_one (a := (⟨_, hV c⟩ : V)) ⟨_, hV c⁻¹⟩ (by ext; simp [hc]))

variable {c : Ω} (d : Finset (ExplicitConstantsFormCarrier Ω F ρ))

theorem imageInProof_5 : ((mvPolynomialSubring (d.image (ExplicitConstantsFormCarrier.smImpl c)) : Finset (Fin ρ → Ω)) : Set (Fin ρ → Ω)) =
    (c • ·) '' (mvPolynomialSubring d : Set (Fin ρ → Ω)) := by
  simp only [mvPolynomialSubring, Finset.coe_image, Set.image_image]
  rfl

theorem imageEqAlgebraMap : ((valuationLtIsAlgebraic (d.image (ExplicitConstantsFormCarrier.smImpl c)) : Finset (submoduleAddSubmonoid F ρ)) : Set (submoduleAddSubmonoid F ρ)) =
    (algebraMap Ω F c • ·) '' (valuationLtIsAlgebraic d : Set (submoduleAddSubmonoid F ρ)) := by
  simp only [valuationLtIsAlgebraic, Finset.coe_image, Set.image_image]
  congr 1
  funext i
  exact (algebraMap_smul F c i.g).symm

theorem injectiveIdentityEqValuation (V : ValuationSubring F) :
    injectiveIdentity (d.image (ExplicitConstantsFormCarrier.smImpl c)) V = V.valuation (algebraMap Ω F c) * injectiveIdentity d V := by
  unfold injectiveIdentity
  rw [Finset.sup_image, ← supIdentity_4]
  congr 1
  funext i
  simp [ExplicitConstantsFormCarrier.smImpl, Algebra.smul_def]

theorem imageEqValuation (V : ValuationSubring F) :
    mvPolynomialPolynomial_3 (d.image (ExplicitConstantsFormCarrier.smImpl c)) V = V.valuation (algebraMap Ω F c) * mvPolynomialPolynomial_3 d V := by
  unfold mvPolynomialPolynomial_3
  rw [Finset.sup_image, ← supIdentity_4]
  congr 1
  funext i
  simp [ExplicitConstantsFormCarrier.smImpl, Algebra.smul_def]

variable {d}

theorem tailGtIdentity_2 (b : Valuation Ω ℝ≥0) (hc : c ≠ 0) : tailGt b (d.image (ExplicitConstantsFormCarrier.smImpl c)) = tailGt b d := by
  ext v
  simp only [tailGt, Set.mem_ofPred_eq, Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rw [imageInProof_5, submoduleIff_39 hc, smul_smul]
  have h : c⁻¹ * (i.smImpl c).c = i.c := by simp [ExplicitConstantsFormCarrier.smImpl, hc]
  rw [h]

theorem algebraMapInProof_87 {E P : Set (Fin ρ → Ω)} {G : Set (submoduleAddSubmonoid F ρ)} {V : ValuationSubring F} {u x σ : F}
    (hc : c ≠ 0) (h : DepTauCardDepData E P G V u x σ) :
    DepTauCardDepData E ((c • ·) '' P) ((algebraMap Ω F c • ·) '' G) V (algebraMap Ω F c * u) x (algebraMap Ω F c * σ) := by
  obtain ⟨p, hp, ⟨c₀, p₀, hp₀, rfl⟩, w, hw⟩ := h
  refine ⟨c₀ • p₀, hp, ⟨c₀ / c, c • p₀, ⟨p₀, hp₀, rfl⟩, ?_⟩, algebraMap Ω F c • w, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ _ hc]
  have key : (fun e => (algebraMap Ω F c * u) • up F e) '' E ∪
      {((algebraMap Ω F c * u) / x) • up F (c₀ • p₀), (algebraMap Ω F c • w, algebraMap Ω F c * σ)} =
      (algebraMap Ω F c • ·) '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c₀ • p₀), (w, σ)}) := by
    rw [Set.image_union, Set.image_pair, Set.image_image]
    congr 1
    · congr 1
      funext e
      rw [smul_smul]
    · rw [smul_smul, mul_div_assoc]
      rfl
  rw [key, submoduleIdentity_211, submoduleIdentity_211, hw]

variable {t : Ω} {E : Ext Ω F ρ r} {n : ℕ} {b : Valuation Ω ℝ≥0}

theorem imageInProof_4 (hc : c ≠ 0) (h : IntegralIdentityLogCondition E n d) : IntegralIdentityLogCondition E n (d.image (ExplicitConstantsFormCarrier.smImpl c)) where
  base := by
    obtain ⟨⟨i, hi, hci⟩, hs⟩ := h.base
    refine ⟨⟨i.smImpl c, Finset.mem_image_of_mem _ hi, mul_ne_zero hc hci⟩, ?_⟩
    rw [imageInProof_5, eq_top_iff]
    intro v _
    rw [submoduleIff_39 hc, hs]
    trivial
  sec V hV := by
    have h1 := algebraMapEqC hV hc
    obtain ⟨h₁, h₂, h₃⟩ := h.sec V hV
    refine ⟨by rw [injectiveIdentityEqValuation, h1, one_mul, h₁], by rw [imageEqValuation, h1, one_mul, h₂], ?_⟩
    intro i' hi' j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have e : (i.smImpl c).g.1 j - (i.smImpl c).g.2 * E.prodMemF V j = algebraMap Ω F c * (i.g.1 j - i.g.2 * E.prodMemF V j) := by
      simp only [ExplicitConstantsFormCarrier.smImpl, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      simp only [Algebra.smul_def]
      ring
    rw [injectiveIdentityEqValuation, h1, one_mul, e, map_mul, h1, one_mul]
    exact h₃ i hi j

theorem imageInProof_16 (hc : c ≠ 0) {V : ValuationSubring F} (h : AtTopMeasureCondition t E b d V) : AtTopMeasureCondition t E b (d.image (ExplicitConstantsFormCarrier.smImpl c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, hsh, heq⟩ := h
  refine ⟨algebraMap Ω F c * u, x, algebraMap Ω F c * σ, mul_ne_zero hC hu, hx, mul_ne_zero hC hσ,
    by rw [map_mul, hvu, injectiveIdentityEqValuation], hxV, ?_, ?_⟩
  · rw [tailGtIdentity_2 b hc, imageInProof_5, imageEqAlgebraMap]
    exact algebraMapInProof_87 hc hsh
  · rw [map_mul] at heq
    have := congrArg (V.valuation (algebraMap Ω F c) ^ 3 * ·) heq
    simp only [map_mul, mul_pow] at this ⊢
    simpa only [mul_assoc, mul_left_comm] using this

theorem imageInProof_14 (hc : c ≠ 0) {V : ValuationSubring F} (h : MatrixZModSubmoduleCondition E d V) : MatrixZModSubmoduleCondition E (d.image (ExplicitConstantsFormCarrier.smImpl c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  intro i' hi'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
  have hsetImpl : {ω | ∃ i' ∈ d.image (ExplicitConstantsFormCarrier.smImpl c), ∃ i'' ∈ d.image (ExplicitConstantsFormCarrier.smImpl c), ω = i'.s • matrixIdentity_10 E.a E.X.D i''.φ} =
      (algebraMap Ω F c • ·) '' {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixIdentity_10 E.a E.X.D i''.φ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i1Impl, h1, rfl⟩, _, ⟨i2Impl, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨i1Impl, h1, i2Impl, h2, rfl⟩, by rw [show (i1Impl.smImpl c).s = algebraMap Ω F c * i1Impl.s from Algebra.smul_def c i1Impl.s, mul_smul]; rfl⟩
    · rintro ⟨_, ⟨i1Impl, h1, i2Impl, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨i1Impl, h1, rfl⟩, _, ⟨i2Impl, h2, rfl⟩, by rw [show (i1Impl.smImpl c).s = algebraMap Ω F c * i1Impl.s from Algebra.smul_def c i1Impl.s, mul_smul]; rfl⟩
  have hInrIdentity_3 : matrixZMod E.κ (i.smImpl c).g = algebraMap Ω F c • matrixZMod E.κ i.g := by
    rw [← matrixZModIdentity_6, ← matrixZModIdentity_6, ← map_smul]
    congr 1
    exact (algebraMap_smul F c i.g).symm
  rw [hsetImpl, submoduleIff_39 hC, hInrIdentity_3, inv_smul_smul₀ hC]
  exact h i hi

theorem imageInProof_18 {μ : PlaceImpl Ω F → ℝ} (h : PlaceValuationSubringCondition_2 t E b d μ) : PlaceValuationSubringCondition_2 t E b (d.image (ExplicitConstantsFormCarrier.smImpl c)) μ := by
  intro y V hV
  obtain ⟨c₀, hc₀, hl, hle⟩ := h y V hV
  refine ⟨c₀, hc₀, hl, ?_⟩
  rw [injectiveIdentityEqValuation, imageEqValuation]
  have := mul_le_mul_right hle (V.valuation (algebraMap Ω F c) ^ 3)
  simp only [mul_pow] at this ⊢
  simpa only [mul_assoc, mul_left_comm] using this

theorem unfoldSmulDefEq_2 [IrreducibleSubmoduleCondition Ω F] (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (X : Frame Ω F) (μ : PlaceImpl Ω F → ℝ) (m : ℤ)
    {a : Ω} (ha : a ≠ 0) (q : F) : sumInProof_4 X μ m (a • q) = sumInProof_4 X μ m q := by
  have : evalLePow Ω (a • q) = evalLePow Ω q := by
    unfold evalLePow
    congr 1
    funext P
    rw [Algebra.smul_def]
    exact P.valuationIdentityIdentity_7 hM hC ha q
  rw [sumInProof_4, sumInProof_4, this]

theorem countImage [IrreducibleSubmoduleCondition Ω F] (hM : PlaceValuationIdentityCondition_2) (hO : PlaceValuationIdentityCondition_3) (hc : c ≠ 0) {μ : PlaceImpl Ω F → ℝ}
    {𝒱 : Finset (ValuationSubring F)} {z : ℝ} (h : CountImpl t E n b d μ 𝒱 z) :
    CountImpl t E n b (d.image (ExplicitConstantsFormCarrier.smImpl c)) μ 𝒱 z where
  theoremProved := h.theoremProved
  depth := imageInProof_18 h.depth
  top q hq hq0Impl hvImpl := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) hq0Impl
    have := h.top (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, hvImpl V hV, imageEqValuation, ← mul_assoc, e, one_mul]
    rwa [unfoldSmulDefEq_2 hM hO _ _ _ (inv_ne_zero hc)] at this
  twist q hq hq0Impl hvImpl := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) hq0Impl
    have := h.twist (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, hvImpl V hV, injectiveIdentityEqValuation, ← mul_assoc, e, one_mul]
    rwa [unfoldSmulDefEq_2 hM hO _ _ _ (inv_ne_zero hc)] at this
  can := h.can

theorem imageInProof_21 (hc : c ≠ 0) (h : SubfieldWittVectorCondition L t E n b d) : SubfieldWittVectorCondition L t E n b (d.image (ExplicitConstantsFormCarrier.smImpl c)) where
  adm := imageInProof_4 hc h.adm
  valuationBound_2 V hV := imageInProof_16 hc (h.valuationBound_2 V hV)
  log V hV := imageInProof_14 hc (h.log V hV)
  hTailGtLeOne := by
    rw [tailGtIdentity_2 b hc]
    exact h.hTailGtLeOne

theorem imageInProof_9 (hc : c ≠ 0) {z y : ℝ} (h : MatrixTailGtCondition E b d z y) : MatrixTailGtCondition E b (d.image (ExplicitConstantsFormCarrier.smImpl c)) z y := by
  unfold MatrixTailGtCondition at h ⊢
  rw [tailGtIdentity_2 b hc]
  exact h

end UltrafilterTendstoAtTopRepData

open UltrafilterTendstoAtTopRepData in
theorem hcAlgebraMap : SubmoduleCoreCondition := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b n d y c hc hG
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨imageInProof_21 hc hF, z, μ, 𝒱, imageInProof_9 hc hP, countImage k.aevalEqAlgebraMap.unfoldVAdd k.aevalEqAlgebraMap.ratFunc hc hC⟩

end Arithmetic.Parshin.CanonicalClassInequality
