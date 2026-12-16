module

public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition2
public import P.DiophantineApplications.EffectiveNumberFieldBounds.IrreducibleIrreducible
public import P.DiophantineApplications.ConsecutiveSquareValues.HboundIsIntegral
public import P.DiophantineApplications.RationalDistanceHeights.IsFractionRingDivSurjective
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Module AbcStatement Arithmetic.V.EffectiveForm

private theorem exceptionalInProof {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : Exceptional e t) (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

private theorem injectiveGtAdd_6 {F : Type} [Field F] [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    Function.Injective fun P : ℚ × ℚ => (P.1 : F) + j * P.2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only at h
  have hbdImpl : b = d := by
    by_contra hNeInProof
    have hsub : ((b - d : ℚ) : F) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hNeInProof
    have hJNeR : j = ((c - a) / (b - d) : ℚ) := by
      push_cast at hsub ⊢
      field_simp
      linear_combination h
    rw [hJNeR] at hj
    have hq : ((c - a) / (b - d)) ^ 2 = (-1 : ℚ) := by exact_mod_cast hj
    nlinarith [sq_nonneg ((c - a) / (b - d))]
  subst hbdImpl
  simp only [add_left_inj, Rat.cast_inj] at h
  rw [h]

private theorem addEqPow_53 {F : Type} [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) {j : F}
    (hj : j ^ 2 = -1) (hτ : τ j = -j) (u v : ℚ) :
    ((u : F) + j * v) * τ ((u : F) + j * v) = ((u ^ 2 + v ^ 2 : ℚ) : F) := by
  rw [map_add, map_mul, map_ratCast, map_ratCast, hτ]
  push_cast
  linear_combination (-(v : F) ^ 2) * hj

private theorem discrBound_5 {F : Type} [Field F] [NumberField F] (hd : finrank ℚ F = 2)
    {j : F} (hj : j ^ 2 = -1) : (discr F).natAbs ≤ 4 := by
  have hint : IsIntegral ℤ j := ⟨Polynomial.X ^ 2 + Polynomial.C 1,
    Polynomial.monic_X_pow_add_C _ two_ne_zero, by simp [hj]⟩
  have hbot : IntermediateField.adjoin ℚ ({j} : Set F) ≠ ⊥ := by
    rw [Ne, IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    rintro ⟨q, hq⟩
    have h : ((q ^ 2 : ℚ) : F) = ((-1 : ℚ) : F) := by push_cast; rw [← hj, ← hq]; rfl
    have := Rat.cast_injective h
    nlinarith [sq_nonneg q]
  have htop : IntermediateField.adjoin ℚ ({j} : Set F) = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_le le_top ?_
    rw [IntermediateField.finrank_top', hd]
    have h1 : finrank ℚ (IntermediateField.adjoin ℚ ({j} : Set F)) ≠ 1 :=
      fun h => hbot (IntermediateField.finrank_eq_one_iff.1 h)
    have h0 : 0 < finrank ℚ (IntermediateField.adjoin ℚ ({j} : Set F)) := finrank_pos
    omega
  have hnorm (ψ : F →+* ℂ) : ‖ψ j‖ ≤ 1 := by
    have h2 : ‖ψ j‖ ^ 2 = 1 := by rw [← norm_pow, ← map_pow, hj, map_neg, map_one, norm_neg,
      norm_one]
    nlinarith [norm_nonneg (ψ j)]
  have hdisc := hboundIsIntegral F j 1 le_rfl hint htop hnorm
  have hpos : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.2 (discr_ne_zero F)
  rw [hd, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) * Real.log (2 * 1) = Real.log 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at hdisc
  have := (Real.log_le_log_iff hpos (by norm_num)).1 hdisc
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  exact_mod_cast this

private theorem logBound_10 {F : Type} [Field F] [NumberField F] (n : ℕ) : ht (n : F) ≤ n := by
  have h := Corollaries.natAbsBound (F := F) n
  push_cast at h
  rw [h]
  have hm : (1 : ℝ) ≤ max |(n : ℝ)| 1 := le_max_right _ _
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < max |(n : ℝ)| 1)
  have hn : max |(n : ℝ)| 1 ≤ n + 1 := max_le (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

private theorem qBound_11 {g : ℕ} {q : ℚ} (hq : NaiveHeightLE g q) : -(g : ℚ) ≤ q := by
  have hnum : (-(g : ℤ)) ≤ q.num := by
    have := hq.1
    omega
  have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hmul : q * q.den = q.num := Rat.mul_den_eq_num q
  have hDerivationEqAeval : -(g : ℚ) ≤ q.num := by exact_mod_cast hnum
  by_contra h
  have h' := not_le.mp h
  have hg : (0 : ℚ) ≤ g := Nat.cast_nonneg g
  nlinarith

private theorem exceptionalInProof_12 {R : ℕ} {q : ℚ} (hq : NaiveHeightLE R q) (y : ℚ) :
    Exceptional (2 * R) ![q, y] := by
  classical
  set H : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.monomial (Finsupp.single 0 1) (q.den : ℤ) - MvPolynomial.monomial 0 q.num with hH
  have hNeInProof : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hc1 : H.coeff (Finsupp.single 0 1) = q.den := by
    simp only [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, hNeInProof.symm, ↓reduceIte,
      sub_zero]
  have hc0 : H.coeff 0 = -q.num := by
    simp only [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, hNeInProof, ↓reduceIte,
      zero_sub]
  have hden : 1 ≤ R := q.den_pos.trans_le hq.2
  refine ⟨H, fun h => ?_, ⟨?_, ?_⟩, ?_⟩
  · have h0 : (q.den : ℤ) = 0 := by rw [← hc1, h]; simp
    exact q.den_ne_zero (by exact_mod_cast h0)
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp; omega)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  · have hsupp : H.support ⊆ {Finsupp.single 0 1, 0} := by
      refine (MvPolynomial.support_sub _ _ _).trans (Finset.union_subset ?_ ?_)
      · exact (MvPolynomial.support_monomial_subset).trans (by simp)
      · exact (MvPolynomial.support_monomial_subset).trans (by simp)
    calc ∑ a ∈ H.support, (H.coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single 0 1, 0} : Finset (Fin 2 →₀ ℕ)), (H.coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = q.den + q.num.natAbs := by rw [Finset.sum_pair hNeInProof, hc1, hc0]; simp
      _ ≤ 2 * R := by have := hq.1; have := hq.2; omega
      _ ≤ 2 ^ (2 * R) := (Nat.lt_two_pow_self).le
  · simp [hH, MvPolynomial.aeval_monomial]

theorem liftCondition_160 : LiftCondition_169 := by
  intro G G' hL hR hFPImpl hCE g P hP hPb x y hdist
  have hG := hL.1
  obtain ⟨F, _, _, hd, τ, j, hj, hτ⟩ := Corollaries.HeightOneSpectrumIsDedekindDomainTheory.irreducibleIrreducible
  set c : ℕ := g + 1 with hc
  set g1 : ℕ := 3 * g + 4 with hg1
  have hPowEqBy_409 : g1 ≤ G^[2] g := by
    have h := hG.mulLeMax (i := 1) (hG.addBound_4 g) (hG.addBound_4 g)
    exact le_trans (by nlinarith) h
  have hb : G g1 ≤ G^[3] g := hG.powBoundInProof_4 hPowEqBy_409
  have hAddEqAddBound_6 : g1 + 2 ≤ G g1 := hG.addBound_4 g1
  have hAlgebraMapEqJInv : ht j = 0 := by
    have h := Corollaries.powEqMul_3 j 4
    rw [show j ^ 4 = 1 by rw [show j ^ 4 = (j ^ 2) ^ 2 by ring, hj]; norm_num,
      Corollaries.singleIdentity_7] at h
    push_cast at h
    linarith
  have hMapRatCast (q : ℚ) (hq : NaiveHeightLE g q) : ht (q : F) ≤ g := (hR F q g).1 hq
  set p : Fin 4 → F := fun i => ((P i).1 : F) + (c : F) + j * (P i).2 with hp
  have hpq (i : Fin 4) : p i = (((P i).1 + c : ℚ) : F) + j * (((P i).2 : ℚ) : F) := by
    simp only [hp]; push_cast; ring
  have hpos (i : Fin 4) : (P i).1 + c ≠ 0 := by
    have := qBound_11 (hPb i).1
    rw [hc]; push_cast
    intro h; linarith
  have hinj : Function.Injective p := by
    intro i k hik
    rw [hpq, hpq] at hik
    have := injectiveGtAdd_6 hj (a₁ := ((P i).1 + c, (P i).2)) (a₂ := ((P k).1 + c, (P k).2)) hik
    simp only [Prod.mk.injEq, add_left_inj] at this
    exact hP (Prod.ext this.1 this.2)
  have hNeInProof (i : Fin 4) : p i ≠ 0 := by
    intro h0
    have h : (((P i).1 + c : ℚ) : F) + j * (((P i).2 : ℚ) : F) =
        ((0 : ℚ) : F) + j * ((0 : ℚ) : F) := by
      rw [← hpq, h0]; simp
    have := injectiveGtAdd_6 hj (a₁ := ((P i).1 + c, (P i).2)) (a₂ := (0, 0)) h
    exact hpos i (Prod.mk.injEq _ _ _ _ ▸ this).1
  have differentiableOnEqExp := Real.log_two_lt_d9
  have hCLeH : ht (c : F) ≤ g + 1 := by
    exact (logBound_10 c).trans_eq (by rw [hc]; push_cast; ring)
  have hph (i : Fin 4) : ht (p i) ≤ g1 := by
    have h1 := Corollaries.addLeLog_2 ((P i).1 : F) (c : F)
    have h2 := Corollaries.mulLeAdd_2 j (((P i).2 : ℚ) : F)
    have h3 := Corollaries.addLeLog_2 (((P i).1 : F) + (c : F)) (j * (((P i).2 : ℚ) : F))
    have ha := hMapRatCast _ (hPb i).1
    have hb' := hMapRatCast _ (hPb i).2
    rw [hg1]; push_cast
    simp only [hp]
    linarith
  have hF : FinrankDiscrCondition_3 g1 F := ⟨by omega, (discrBound_5 hd hj).trans (by omega)⟩
  set z : F := (x : F) + (c : F) + j * y with hz
  have hSubgroupIdentity : τ z = (x : F) + (c : F) - j * y := by
    rw [hz, map_add, map_add, map_mul, map_ratCast, map_natCast, map_ratCast, hτ]; ring
  have hsq (i : Fin 4) : ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2 := by
    obtain ⟨t, ht⟩ := hdist i
    refine ⟨t, ?_⟩
    have hsub : z - p i = ((x - (P i).1 : ℚ) : F) + j * ((y - (P i).2 : ℚ) : F) := by
      simp only [hz, hp]; push_cast; ring
    rw [hsub, addEqPow_53 τ hj hτ, ht]
    push_cast; ring
  rcases hFPImpl g1 F τ p hF hinj hNeInProof hph z hsq with hex | houseInProof_9
  ·
    rw [hSubgroupIdentity] at hex
    have h := hCE (G g1) c F τ j hd hj hτ (by omega) x y hex
    exact exceptionalInProof h (hL.le (hG.powBoundInProof_4 hb) (by norm_num))
  ·
    set b : ℕ := G g1 with hBEqMatrix
    have hxz : (x : F) = (z + τ z) / 2 - c := by rw [hSubgroupIdentity, hz]; field_simp; ring
    have h2 : ht (2 : F) ≤ Real.log 2 := by
      have := Corollaries.addLeLog_2 (1 : F) 1
      rw [one_add_one_eq_two, Corollaries.singleIdentity_7] at this; linarith
    have hxh : ht (x : F) ≤ ((3 * b : ℕ) : ℝ) := by
      have h1 := Corollaries.subLeLog ((z + τ z) / 2) (c : F)
      have h3 := Corollaries.logBound_11 (z + τ z) 2
      have h4 := Corollaries.addLeLog_2 z (τ z)
      rw [isFractionRingDivSurjective F τ] at h4
      have hgb : (g : ℝ) + 4 ≤ b := by exact_mod_cast (by omega : g + 4 ≤ b)
      rw [hxz]; push_cast
      linarith
    have hxR := (hR F x (3 * b)).2 hxh
    refine exceptionalInProof (exceptionalInProof_12 hxR y) (hL.le (i := 6) ?_ (by norm_num))
    have h3 : 3 ≤ G^[3] g := hG.up ((by norm_num : 3 ≤ 1000).trans (hG.powBoundInProof_7 g)) (by norm_num)
    have h3bImpl : 3 * b ≤ G^[4] g := hG.mulLeMax h3 hb
    have hR' : 3 ^ (3 * b) ≤ G^[5] g := hG.derivIdealSheafIterate_pow_le (hG.up h3 (by norm_num)) h3bImpl
    exact hG.mulLeMax (hG.up ((by norm_num : 2 ≤ 1000).trans (hG.powBoundInProof_7 g)) (by norm_num)) hR'

end Corollaries.EffectiveNumberFieldBounds
