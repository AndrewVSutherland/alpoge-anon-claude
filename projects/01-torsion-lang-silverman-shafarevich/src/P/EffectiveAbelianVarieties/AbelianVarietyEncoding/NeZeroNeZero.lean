import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Cover

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory MvPolynomial SubgroupRingAutCoverCoverData

variable {K : snocLast} {e : AlgebraicNumbers →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : SubgroupRingAutCoverCoverData g q m C (submoduleMatrix_2 (e '' K))} {Y' : SubgroupRingAutCoverCoverData g q m' C' (submoduleMatrix_2 (e '' K))} {c : SpacePtsConditionCondition g k m}
  {c' : SpacePtsConditionCondition g k m'}

private theorem aevalIdentity_30 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R') (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j, y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((ThetaConstants.K.NumberFieldFinrankCondition_7.sumEqZero_2 φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sumIdentity_360 {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β] (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem valueNeZero_680 (k₀ : k ≠ 0) : denseInProof_2 g k ≠ 0 := by
  unfold denseInProof_2 denseInProof
  positivity

private theorem bNeMvPolynomial {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : toLexInProof (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), SpanBoundArithmeticActionCondition.up l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := SpanBoundArithmeticActionCondition.polynomialIdentity (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show SpanBoundArithmeticActionCondition.up (0 : toLexInProof (Fin g) s) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem mulIdentity_358 (l : ToLexDenseCarrier g k) :
    coverInProof l = ((16 * denseInProof_2 g k : ℕ) : ℝ)⁻¹ • weierstrassPIdentity (SpanBoundArithmeticActionCondition.up l) := by
  rw [coverInProof, nNeValuation, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem mvPolynomialIdentity_59 (k₀ : k ≠ 0) (l : ToLexDenseCarrier g k) : ∃ l' : ToLexDenseCarrier g k,
    (∃ t, SpanBoundArithmeticActionCondition.up l' = 2 • (SpanBoundArithmeticActionCondition.up l + (8 * k * denseInProof_2 g k) • t)) ∧ ∀ {m C} [AddCommGroup C] {Γ}
      (Y : SubgroupRingAutCoverCoverData g q m C Γ), q ∣ k → Y.cover.map (coverInProof l') = Y.cover.map (2 • coverInProof l) := by
  obtain ⟨l', t, h⟩ := bNeMvPolynomial (s := 16 * k * denseInProof_2 g k)
    (by have := valueNeZero_680 (g := g) k₀; positivity) (2 • SpanBoundArithmeticActionCondition.up l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [coverIdentity_2 k₀ hq h, mulIdentity_358, two_smul, two_smul, SpanBoundArithmeticActionCondition.addIdentity_8, smul_add]

variable {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}

private theorem SubgroupRingAutCoverCoverData.LinearMatrixCoverCoverData.congr {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.LinearMatrixCoverCoverData Y' U) {a b : V (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem SubgroupRingAutCoverCoverData.LinearMatrixCoverCoverData.valuationLeSize {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.LinearMatrixCoverCoverData Y' U) {a : V (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def mvPolynomialLeCard (k : ℕ) (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (ToLexDenseCarrier g k × ToLexDenseCarrier g k) :=
  {p | (16 * denseInProof_2 g k) • Y.cover.map (coverInProof p.1) = 0 ∧
    Y'.cover.map (U (coverInProof p.1)) = Y'.cover.map (coverInProof p.2)}

private theorem swapIdentity_3 (h : Y.LinearMatrixCoverCoverData Y' U) (h' : Y'.LinearMatrixCoverCoverData Y U.symm) :
    Prod.swap ⁻¹' mvPolynomialLeCard Y Y' k U = mvPolynomialLeCard Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.valuationLeSize hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.valuationLeSize hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem neZeroCover (v : c.IsAdmissibleImpl K n) (dvd : q ∣ k) (t : Y.ValueCondition e c) (t' : Y'.ValueCondition e c')
    {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.LinearMatrixCoverCoverData Y' U) (formsImpl : ∃ G, Y.ArithmeticAbelianHeightsCondition_4 Y' d (Y.evalDistinctEqComapSubmodule Y' U) G) :
    c.RealZMODConditionElimCondition c' q d (mvPolynomialLeCard Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := valueNeZero_680 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * denseInProof_2 g k) • Y.cover.map (coverInProof l) = 0 := by
      rw [← map_nsmul, mulIdentity_358, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity), hx,
        show weierstrassPIdentity (q • x) = q • weierstrassPIdentity x from map_nsmul (mkInProof g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := coverEqP k₀ dvd (h.valuationLeSize z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := formsImpl
  choose w hw using fun i => derivationEqAlgebraMap_2 (hG i)
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  have origin : ∀ i, Y.valueIdentity 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.valueIdentity, mulIdentity_358, show SpanBoundArithmeticActionCondition.up (0 : ToLexDenseCarrier g k) = 0 from rfl,
      SpanBoundArithmeticActionCondition.valueEqZero_40, smul_zero]
  obtain ⟨y, hy, y₀⟩ := aevalIdentity_30 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ mvPolynomialLeCard Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (coverInProof p.1) (coverInProof p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.valueIdentity, t'.valueIdentity] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sumIdentity_360 _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sumIdentity_360 _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sumIdentity_360 _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.valueIdentity 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by rwa [sumIdentity_360 _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sumIdentity_360 _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sumIdentity_360 _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2, sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem injectiveMapMul (t : Y.ValueCondition e c) {s : RingAut AlgebraicNumbers} {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : ToLexDenseCarrier g k}
    (h : Y.action σ (Y.cover.map (coverInProof l)) = Y.cover.map (coverInProof l')) : c.NullCondition s l l' := by
  obtain ⟨a, ha⟩ := actionIffValueIdentity.1 h
  simp only [t.valueIdentity, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem SpacePtsConditionCondition.neZeroNeZero (v : c.IsAdmissibleImpl K n) (v' : c'.IsAdmissibleImpl K n') (dvd : q ∣ k) (t : Y.ValueCondition e c)
    (t' : Y'.ValueCondition e c') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)} (h : Y.LinearMatrixCoverCoverData Y' U) (h' : Y'.LinearMatrixCoverCoverData Y U.symm)
    (formsImpl : ∃ G, Y.ArithmeticAbelianHeightsCondition_4 Y' d (Y.evalDistinctEqComapSubmodule Y' U) G) (coverInProof_3 : ∃ G, Y'.ArithmeticAbelianHeightsCondition_4 Y d (Y'.evalDistinctEqComapSubmodule Y U.symm) G) :
    c.SmoothHypersurfacesSubmoduleChart c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := valueNeZero_680 (g := g) k₀
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  refine ⟨mvPolynomialLeCard Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_, neZeroCover v dvd t t' h formsImpl, ?_⟩
  · have z : coverInProof (0 : ToLexDenseCarrier g k) = 0 := by
      rw [mulIdentity_358, show SpanBoundArithmeticActionCondition.up (0 : ToLexDenseCarrier g k) = 0 from rfl, SpanBoundArithmeticActionCondition.valueEqZero_40, smul_zero]
    simp [mvPolynomialLeCard, z]
  · obtain ⟨l, h₁, h₂⟩ := mvPolynomialIdentity_59 (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := mvPolynomialIdentity_59 (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := ComplexTori.T.existsRingAut_2 e s.1
    let τ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * denseInProof_2 g k) • Y.action τ (Y.cover.map (coverInProof p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := coverEqP k₀ dvd z
    obtain ⟨l', hl'⟩ := coverEqP k₀ dvd (h.valuationLeSize (hl ▸ z))
    have act := h.action τ (16 * denseInProof_2 g k) _ _ (by positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, injectiveMapMul t hσ hl.symm,
      injectiveMapMul t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [swapIdentity_3 h h']
    exact neZeroCover v' dvd t' t h' coverInProof_3

end ExplicitAbelianVarieties
