import P.FaltingsHeightBounds.SmoothModels.Points3

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.MvPolynomialIdealCondition_5
open CategoryTheory AlgebraicGeometry MvPolynomial ExplicitAbelianVarieties

variable {O ι : Type} [CommRing O] {f : MvPolynomial ι O} {d₀ : ℕ} (M : IdealMvPolynomialSpaceProjData (Ideal.span {f}))
  {F : Type} [Field F]

private theorem evalEqZero_176 (hf : f.IsHomogeneous d₀) {k : ι} (a : M.ring k →+* F) (c : F) :
    eval₂ (a.comp ((M.pNeTotalDegree k).comp C)) (c • fun i => a (M.pNeTotalDegree k (X i))) f = 0 := by
  have h := RingHom.congr_fun (show a.comp (M.pNeTotalDegree k) =
      eval₂Hom (a.comp ((M.pNeTotalDegree k).comp C)) (fun i => a (M.pNeTotalDegree k (X i))) from
    MvPolynomial.ringHom_ext (fun o => by simp) (fun i => by simp)) f
  simp only [RingHom.comp_apply, coe_eval₂Hom, M.evalEqZero_6 k f (Ideal.mem_span_singleton_self f), map_zero] at h
  rw [ChartsAndUniformization.evalIdentity_49 hf, ← h, mul_zero]

private theorem existsSubsingletonSpec (Q : Spec (.of F) ⟶ M.space.left) : ∃ e y, AlgebraMapHahnSeriesCondition M Q e y := by
  have : Subsingleton (Spec (.of F)) := (inferInstance : Subsingleton (PrimeSpectrum F))
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  obtain ⟨k, z, hz⟩ := M.cover (Q x)
  have hr : Set.range Q ⊆ Set.range (M.chartImpl k) := by
    rintro _ ⟨x', rfl⟩
    exact ⟨z, by rw [hz, Subsingleton.elim x' x]⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (M.chartImpl k) Q hr)
  refine ⟨a.hom.comp ((M.pNeTotalDegree k).comp C), fun i => a.hom (M.pNeTotalDegree k (X i)), k, 1, a.hom, ?_, fun o => rfl,
    fun i => by simp⟩
  rw [CommRingCat.ofHom_hom, ha, IsOpenImmersion.lift_fac]

private theorem evalEqDerivative (hf : f.IsHomogeneous d₀) {k l : ι} (a : M.ring k →+* F) (b : M.ring l →+* F)
    (h : Spec.map (CommRingCat.ofHom a) ≫ M.chartImpl k = Spec.map (CommRingCat.ofHom b) ≫ M.chartImpl l) :
    ∃ t : F, ∀ i, a (M.pNeTotalDegree k (X i)) = t * b (M.pNeTotalDegree l (X i)) := by
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  have hw : b (M.pNeTotalDegree l (X k)) ≠ 0 := by
    have hmem : Spec.map (CommRingCat.ofHom b) x ∈ M.chartImpl l ⁻¹ᵁ (M.chartImpl k).opensRange := by
      show M.chartImpl l (Spec.map (CommRingCat.ofHom b) x) ∈ (M.chartImpl k).opensRange
      rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [M.preimage] at hmem
    have hmemImpl : M.pNeTotalDegree l (X k) ∉ (Spec.map (CommRingCat.ofHom b) x).asIdeal := hmem
    intro h0
    exact hmemImpl (by rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]; exact Ideal.mem_comap.2 (by
      rw [CommRingCat.hom_ofHom, h0]; exact zero_mem _))
  let ψ : MvPolynomial ι O →+* F :=
    eval₂Hom (b.comp ((M.pNeTotalDegree l).comp C)) ((b (M.pNeTotalDegree l (X k)))⁻¹ • fun i => b (M.pNeTotalDegree l (X i)))
  have hMvPolynomialIdentity_11 : ∀ i, ψ (X i) = (b (M.pNeTotalDegree l (X k)))⁻¹ * b (M.pNeTotalDegree l (X i)) := fun i => by simp [ψ]
  have hIdealSpan : ∀ p ∈ Ideal.span {f}, ψ p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, show ψ f = 0 from evalEqZero_176 M hf b _, mul_zero]
  obtain ⟨a', ha'⟩ := M.lift k F ψ (by rw [hMvPolynomialIdentity_11]; exact inv_mul_cancel₀ hw) hIdealSpan
  have hg := M.glue k l F a' b _ (isUnit_iff_ne_zero.2 (inv_ne_zero hw))
    (fun o => by rw [← RingHom.comp_apply a', ha']; simp [ψ])
    (fun i => by rw [← RingHom.comp_apply a', ha', hMvPolynomialIdentity_11])
  have heq : a' = a := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (M.chartImpl k)).1 (hg.trans h.symm)))
  exact ⟨_, fun i => by rw [← heq, ← RingHom.comp_apply a', ha', hMvPolynomialIdentity_11]⟩

theorem pointsImpl : PointsImpl := by
  intro O ι _ f d₀ M hf F _ Q
  refine ⟨existsSubsingletonSpec M Q, fun e y complexInProof_11 => ?_⟩
  obtain ⟨k, u, a, hQ, hc, hy⟩ := complexInProof_11
  have hy' : y = (u : F) • fun i => a (M.pNeTotalDegree k (X i)) := funext fun i => by rw [hy]; rfl
  have he : e = a.comp ((M.pNeTotalDegree k).comp C) := RingHom.ext fun o => (hc o).symm
  refine ⟨fun h0 => u.ne_zero ?_, ?_, ?_, fun Q' y' h' => ?_⟩
  · have := congrFun h0 k
    rw [hy, M.hOneIdentity_7, map_one, mul_one] at this
    exact this
  · rw [hy', he]
    exact evalEqZero_176 M hf a u
  · rw [hQ, Category.assoc, M.hChartEqSpecMap, he, CommRingCat.ofHom_comp, Spec.map_comp]
  · obtain ⟨k', u', a', hQ', hc', hHQHc⟩ := h'
    constructor
    · intro hAddBound_19
      obtain ⟨t, ht⟩ := evalEqDerivative M hf a' a (hQ'.symm.trans (hAddBound_19.trans hQ))
      refine ⟨u' * t * (u : F)⁻¹, funext fun i => ?_⟩
      rw [hHQHc, ht, Pi.smul_apply, hy, smul_eq_mul, mul_assoc (_ * t), inv_mul_cancel_left₀ u.ne_zero, mul_assoc]
    · rintro ⟨t, rfl⟩
      have ht : t ≠ 0 := by
        rintro rfl
        have := hHQHc k'
        rw [zero_smul, Pi.zero_apply, M.hOneIdentity_7, map_one, mul_one] at this
        exact u'.ne_zero this.symm
      have e1 : ∀ i, (u' : F) * a' (M.pNeTotalDegree k' (X i)) = t * (u * a (M.pNeTotalDegree k (X i))) := fun i =>
        (hHQHc i).symm.trans (by rw [Pi.smul_apply, hy, smul_eq_mul])
      have hg := M.glue k' k F a' a ((u' : F)⁻¹ * t * u)
        (isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero u'.ne_zero) ht) u.ne_zero))
        (fun o => (hc' o).trans (hc o).symm)
        (fun i => by rw [mul_assoc, mul_assoc, ← e1 i, ← mul_assoc, inv_mul_cancel₀ u'.ne_zero, one_mul])
      rw [hQ', hQ]
      exact hg

end Arithmetic.AbelianHeights.SmoothPlaces.MvPolynomialIdealCondition_5
