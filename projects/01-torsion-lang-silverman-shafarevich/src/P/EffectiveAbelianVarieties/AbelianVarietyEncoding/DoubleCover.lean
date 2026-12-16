import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Cover

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory MvPolynomial SubgroupRingAutCoverCoverData

variable {K : snocLast} {e : AlgebraicNumbers →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : SubgroupRingAutCoverCoverData g q m C (submoduleMatrix_2 (e '' K))} {Y' : SubgroupRingAutCoverCoverData g q m' C' (submoduleMatrix_2 (e '' K))} {c : SpacePtsConditionCondition g k m}
  {c' : SpacePtsConditionCondition g k m'}

theorem SpacePtsConditionCondition.DoubleCoverData.symm {S} (h : c.DoubleCoverData c' K q d S) : c'.DoubleCoverData c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, intermediateFieldAlgebraicNumbers, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := intermediateFieldAlgebraicNumbers s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem mulIdentity_358 (l : ToLexDenseCarrier g k) :
    coverInProof l = ((16 * denseInProof_2 g k : ℕ) : ℝ)⁻¹ • weierstrassPIdentity (SpanBoundArithmeticActionCondition.up l) := by
  rw [coverInProof, nNeValuation, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem valueEqZero_469 {l : ToLexDenseCarrier g k} (h : SpanBoundArithmeticActionCondition.up l = 0) : coverInProof l = 0 := by
  rw [mulIdentity_358, h, SpanBoundArithmeticActionCondition.valueEqZero_40, smul_zero]

private theorem coverIdentity_5 (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : ToLexDenseCarrier g k}
    (h : ∃ t, SpanBoundArithmeticActionCondition.up l' = 2 • (SpanBoundArithmeticActionCondition.up l + (8 * k * denseInProof_2 g k) • t)) :
    Y.cover.map (coverInProof l') = 2 • Y.cover.map (coverInProof l) := by
  obtain ⟨t, h⟩ := h
  rw [coverIdentity_2 k₀ hq (x := 2 • SpanBoundArithmeticActionCondition.up l) (t := t) (by rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    mulIdentity_358, smul_comm 2, show weierstrassPIdentity (2 • SpanBoundArithmeticActionCondition.up l) = 2 • weierstrassPIdentity (SpanBoundArithmeticActionCondition.up l) from map_nsmul (mkInProof g) 2 _]

private theorem actionEqCover (t : Y.ValueCondition e c) {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)} {s : RingAut AlgebraicNumbers}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : ToLexDenseCarrier g k} (h : c.NullCondition s l l') :
    Y.action σ (Y.cover.map (coverInProof l)) = Y.cover.map (coverInProof l') :=
  actionIffValueIdentity.2 ((mulIff_7 (valueIdentityNeZero _)).2 fun i j => by
    simp only [t.valueIdentity, hs, ← map_mul, h i j])

private theorem isDense_2 {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : ToLexDenseCarrier g k, (∃ t, SpanBoundArithmeticActionCondition.up l = q • t) → Y.cover.map (coverInProof l) ∈ S) : Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : denseInProof_2 g k ≠ 0 := by
    unfold denseInProof_2 denseInProof
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : denseInProof_2 g k = q * (16 * q * R.factorial * (u * denseInProof g (16 * k))) := by
    rw [denseInProof_2]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.evalIffGtMul.isTheta i).formInProof) hQ).valueNeZero_99 Y.cover.pNeEval (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := SpanBoundArithmeticActionCondition.polynomialIdentity (m := 16 * k * denseInProof_2 g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : SpanBoundArithmeticActionCondition.up b = q • l + (16 * k * denseInProof_2 g k) • (-l') := by
    rw [zero_add b, show SpanBoundArithmeticActionCondition.up (0 : ToLexDenseCarrier g k) = 0 by ext <;> simp [SpanBoundArithmeticActionCondition.up], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (coverIdentity_2 (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v hvImpl => ⟨l + (16 * v * denseInProof_2 g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [hvImpl]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [valueIdentity, show weierstrassPIdentity (q • l) = q • weierstrassPIdentity l from map_nsmul (mkInProof g) q l, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, nNeValuation, hM]
  congr 2
  push_cast
  field_simp

theorem SpacePtsConditionCondition.DoubleCoverData.coverGt {S} (h : c.DoubleCoverData c' K q d S) (v : c.IsAdmissibleImpl K n)
    (dvd : q * q * (denseInProof_5 g q d).factorial ∣ k) (t : Y.ValueCondition e c) (t' : Y'.ValueCondition e c') :
    Y.InrInlCondition_4 Y' d ((fun p => (Y.cover.map (coverInProof p.1), Y'.cover.map (coverInProof p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, intermediateFieldAlgebraicNumbers, ⟨normLePow, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [valueEqZero_469, z₁, z₂]⟩, ?_, fun σ => ?_, isDense_2 v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (coverIdentity_5 v.ne_zero hq u) (coverIdentity_5 v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := ComplexTori.T.existsIsAlgClosureAlgebraicNumbers e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := intermediateFieldAlgebraicNumbers ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (actionEqCover t hs u).symm (actionEqCover t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := normLePow l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => isHomogeneousEqSum_2 fun μ => e (G i μ)
  have table (l i) : eval (Y.valueIdentity (coverInProof l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.valueIdentity, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← valueEqZero_469 z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := coverIffValueIdentity.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := coverIffValueIdentity.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (mulIff_7 (x := fun i => eval (Y.valueIdentity (coverInProof p.1)) (Q i))
    (Y'.valueIdentityNeZero (coverInProof p.2))).2 fun i j => by
      simp only [table, t'.valueIdentity, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.valueIdentity a = _ from _root_.funext hκ, mvPolynomialIdentity_21 (hQ i), hu, hκ']
  ring

end ExplicitAbelianVarieties
