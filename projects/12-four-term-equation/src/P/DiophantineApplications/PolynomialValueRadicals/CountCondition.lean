import P.DiophantineApplications.PolynomialValueRadicals.Count

namespace Arithmetic.LevelSeven.Field
open MvPolynomial Arithmetic.LevelSeven.ExplicitInequalitiesImpl NumberField Height Module

theorem mvPolynomialIdentity_28 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (c : Fin 4 → Fin 3 → ℤ) (x y : R) (k : Fin 4) :
    i (natDegreeNeEval c 1 x y k) = natDegreeNeEval c 1 (i x) (i y) k := by simp [natDegreeNeEval]

theorem aevalEqZero_116 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) {Ψ : MvPolynomial (Fin 2) ℤ} {x y : R}
    (h : aeval ![x, y] Ψ = 0) : aeval ![i x, i y] Ψ = 0 := by
  have := congrArg i.toIntAlgHom h
  rw [map_zero, comp_aeval_apply] at this
  convert this using 3
  ext k; fin_cases k <;> rfl

theorem addLtCard {n J : ℕ} (hn : 3 ≤ n) : 2 * (J + boundRange n) ^ 6 + (J + boundRange n) ^ 3 + boundRange n + (3 * n + 2) + 20 ≤ (J + boundRange n) ^ 7 := by
  have a : 9 * n ≤ boundRange n := Nat.le_self_pow (by norm_num) _
  have b : J + boundRange n ≤ (J + boundRange n) ^ 6 := Nat.le_self_pow (by norm_num) _
  have c : (J + boundRange n) ^ 3 ≤ (J + boundRange n) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d : (J + boundRange n) ^ 6 * 6 ≤ (J + boundRange n) ^ 7 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem countCondition : CountCondition_4 := by
  intro e C G G' A hT hL hZImpl hC hU h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 F _ _ s p
  refine or_iff_not_imp_left.2 fun no => ?_
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have finsuppStrictBound : 0 ≤ countHeightOneSpectrum s := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have sh := h2 F (e 3)
  have toNNRealSubmodule : 3 ≤ (e 3 + 3) ^ 3 := (Nat.le_add_left 3 _).trans (Nat.le_self_pow (by norm_num) _)
  generalize (e 3 + 3) ^ 3 = n at sh toNNRealSubmodule ⊢
  have SubmoduleSubmonoidMatrixCondition : (5 : ℝ) ≤ boundRangeBound_2 n := by exact_mod_cast (by unfold boundRangeBound_2; omega : 5 ≤ boundRangeBound_2 n)
  have num : (2 * (boundRangeBound G n + boundRange n) ^ 6 + (boundRangeBound G n + boundRange n) ^ 3 + boundRange n + (3 * n + 2) + 20 : ℝ) ≤ (boundRangeBound G n + boundRange n) ^ 7 := by
    exact_mod_cast addLtCard toNNRealSubmodule
  unfold bound
  generalize hS : ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (finrank ℚ F * boundRangeBound G n + 1)).sup fun p =>
    A p.1 (oneLeMulOfOneLeOfOneLe_3 n) p.2 (2 * boundRangeBound_2 n)) = S
  suffices h : logHeight s ≤ 2 * boundRangeBound_2 n * countHeightOneSpectrum s + (5 * C 3 (finrank ℚ F) + finrank ℚ F * (2 * boundRangeBound_2 n * S *
      (1 + G' (finrank ℚ F * boundRangeBound G n) * (1 + boundRangeBound G n)))) * (1 + Real.log |(discr F : ℝ)|) +
      finrank ℚ F * (2 * (boundRangeBound G n + boundRange n) ^ 6 + (boundRangeBound G n + boundRange n) ^ 3 + boundRange n + (3 * n + 2) + 20) by
    have a := mul_le_mul_of_nonneg_left num d0.le
    have b : (0 : ℝ) ≤ finrank ℚ F * (boundRangeBound G n + boundRange n) ^ 7 * Real.log |(discr F : ℝ)| := by positivity
    push_cast; linarith
  have p1 : (0 : ℝ) ≤ C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have p2 : (0 : ℝ) ≤ finrank ℚ F * (boundRangeBound_2 n * S * (1 + G' (finrank ℚ F * boundRangeBound G n) * (1 + boundRangeBound G n))) *
    (1 + Real.log |(discr F : ℝ)|) := by positivity
  have p3Impl : (0 : ℝ) ≤ finrank ℚ F * (boundRangeBound G n + boundRange n) ^ 6 := by positivity
  have primrecGtPair : (0 : ℝ) ≤ finrank ℚ F * (boundRangeBound G n + boundRange n) ^ 3 := by positivity
  have primrecGt : (0 : ℝ) ≤ finrank ℚ F * boundRange n := by positivity
  have mulVecAddMulVecSmul : (0 : ℝ) ≤ finrank ℚ F * n := by positivity
  have baseInProof := mul_le_mul_of_nonneg_right SubmoduleSubmonoidMatrixCondition finsuppStrictBound
  obtain ⟨H, H0, hH, hs⟩ | h := h1 e C hT F s p
  swap
  · linarith
  obtain ⟨Ψ, c, b, x, y, fr⟩ := sh H s H0 hH hs p
  obtain ⟨f, smImpl, comapIffValuation⟩ := h3 F n Ψ c s b x y fr
  obtain ⟨c1, c2⟩ := h12 F n Ψ c s b x y fr
  have hx : logHeight₁ x = finrank ℚ F * ht x := (mul_div_cancel₀ _ d0.ne').symm
  by_cases z : Polynomial.aeval x f = 0
  · have := mul_le_mul_of_nonneg_left (c2 f smImpl z) d0.le
    linarith
  obtain ⟨r, hr, Φ, hΦ, part⟩ := h4 F n Ψ c s b x y fr f smImpl comapIffValuation
  obtain ⟨E, _, _, toNNRealInProof, r', -, Φ', latticeInProof_18, cert⟩ := h8Impl F n Ψ c s b x y fr G f hZImpl smImpl ⟨r, hr, Φ, hΦ, fun j => by
    obtain ⟨L, _, _, X, Y, P⟩ := part j
    refine h6Impl _ _ _ _ L X Y P ((h5 _ _ _ _ L X Y P).resolve_right fun o => no ?_)
    have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    refine h7 F n Ψ c s b x y fr (AlgebraicClosure L) (algebraMap L _ X) (algebraMap L _ Y)
      ((transcendental_algebraMap_iff (algebraMap L _).injective).2 (P.field.2.1.of_tower_top ℚ))
      (aevalEqZero_116 _ ?_) (funext (mvPolynomialIdentity_28 (algebraMap L (AlgebraicClosure L)) c X Y) ▸ o)
    rw [← aeval_map_algebraMap ℂ, algebraMap_int_eq, ← hΦ, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) P.field.2.2.2.1⟩
  obtain ⟨M, _, _, i, i', sM⟩ := hC _ F E (Nat.mul_le_mul_left _ toNNRealInProof.1)
  have ptsImage : Frame n Ψ c (i ∘ s) (i b) (i x) (i y) := ⟨fr.size, fr.vanishingIdealEqIdeal, fr.inf, fr.sum, fr.gEqInl,
    ⟨⟨by simp only [Function.comp_apply, ← map_sum, p.1, map_zero], fun k => (map_ne_zero i).2 (p.2.1 k),
      fun j k h => by simpa only [Function.comp_apply, ← map_add] using (map_ne_zero i).2 (p.2.2 j k h)⟩,
      fun k => by rw [Function.comp_apply, fr.point.2.1, map_mul, mvPolynomialIdentity_28], aevalEqZero_116 i fr.point.2.2⟩⟩
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, eval ![i x, i y] (map i' (Φ' j)) = 0 := by
    rw [← Finset.prod_eq_zero_iff, ← map_prod, ← map_prod, latticeInProof_18, map_map, eval_map,
      RingHom.ext_int (i'.comp _) (algebraMap ℤ M)]
    exact ptsImage.point.2.2
  have wittVectorLow : Polynomial.aeval (i x) f ≠ 0 := by
    rw [show Polynomial.aeval (i x) f = i (Polynomial.aeval x f) from Polynomial.aeval_algHom_apply i.toIntAlgHom x f]
    exact (map_ne_zero i).2 z
  have natDegreeBound := h11Impl M n Ψ c _ _ _ _ ptsImage (boundRangeBound G n) f _ smImpl hj (h9Impl n c f E M i' _ _ _ (fun q hq => (hU E M i' q).trans_le
    ((div_le_self (zero_le_logHeight₁ q) (by exact_mod_cast finrank_pos)).trans hq)) (cert j)) wittVectorLow
  have ae : Polynomial.aeval (i x) (f.map (Int.castRingHom ℚ)) = Polynomial.aeval (i x) f :=
    Polynomial.aeval_map_algebraMap ℚ _ f
  have ln := hL f smImpl.1 (oneLeMulOfOneLeOfOneLe_3 n) _ (2 * boundRangeBound_2 n) smImpl.2.2 M rfl (i x) (ae ▸ wittVectorLow)
  rw [ae, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at ln
  rw [hU F M i x] at natDegreeBound ln
  rcases natDegreeBound with natDegreeBound | natDegreeBound
  · have := mul_le_mul_of_nonneg_left natDegreeBound d0.le
    linarith
  have valueEqZero_22 : 0 ≤ Real.log |(discr M : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero M))
  have a1 : (A f.natDegree (oneLeMulOfOneLeOfOneLe_3 n) (finrank ℚ M) (2 * boundRangeBound_2 n) : ℝ) * (1 + Real.log |(discr M : ℝ)|) ≤
      S * ((1 + G' (finrank ℚ F * boundRangeBound G n) * (1 + boundRangeBound G n)) * (1 + Real.log |(discr F : ℝ)|)) := by
    refine mul_le_mul (Nat.cast_le.2 (hS ▸ Finset.le_sup (f := fun p : ℕ × ℕ => A p.1 (oneLeMulOfOneLeOfOneLe_3 n) p.2 (2 * boundRangeBound_2 n))
      (b := (f.natDegree, finrank ℚ M)) (Finset.mem_product.2 ⟨Finset.mem_range_succ_iff.2 smImpl.2.1,
        Finset.mem_range_succ_iff.2 sM.1⟩))) ?_ (by positivity) (by positivity)
    have g : (0 : ℝ) ≤ G' (finrank ℚ F * boundRangeBound G n) := by positivity
    have a := mul_le_mul_of_nonneg_left toNNRealInProof.2 g
    have b : (0 : ℝ) ≤ G' (finrank ℚ F * boundRangeBound G n) * boundRangeBound G n * Real.log |(discr F : ℝ)| := by positivity
    have := sM.2
    linarith
  have inlInr_2 : (0 : ℝ) ≤ boundRangeBound_2 n := by positivity
  have a2 := mul_le_mul_of_nonneg_left (ln.trans (add_le_add le_rfl a1)) inlInr_2
  have a3 := mul_le_mul_of_nonneg_left (h10Impl F M i s p.2.1) inlInr_2
  have a4Impl : (boundRangeBound_2 n : ℝ) * (1 / (((2 * boundRangeBound_2 n : ℕ) : ℝ) + 1)) * ht x ≤ 1 / 2 * ht x :=
    mul_le_mul_of_nonneg_right (by rw [mul_one_div, div_le_iff₀ (by positivity)]; push_cast; linarith)
      (div_nonneg (zero_le_logHeight₁ x) d0.le)
  rw [mul_div_assoc, mul_div_assoc] at natDegreeBound
  have ackBound_2 : ht x ≤ 2 * (boundRangeBound_2 n * (countHeightOneSpectrum s / finrank ℚ F)) + 2 * (boundRangeBound G n + boundRange n) ^ 6 + 2 * (boundRangeBound_2 n * (S *
      ((1 + G' (finrank ℚ F * boundRangeBound G n) * (1 + boundRangeBound G n)) * (1 + Real.log |(discr F : ℝ)|)))) := by linarith
  have ackBound_3 := mul_le_mul_of_nonneg_left ackBound_2 d0.le
  have a7 : finrank ℚ F * (boundRangeBound_2 n * (countHeightOneSpectrum s / finrank ℚ F)) = boundRangeBound_2 n * countHeightOneSpectrum s := by field_simp
  linarith

end Arithmetic.LevelSeven.Field
