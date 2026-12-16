module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

private lemma coeffZeroEqConstantCoeffApplyCoeff {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : ConstantCoeffCondition W P) :
    ConstantCoeffCondition (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    h1, map_zero], by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, h2, map_zero], ?_⟩
  have := congrArg (PowerSeries.map f) h3
  simpa [map_add, map_mul, map_pow] using this

private lemma mapSubMapMulEq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    corollariesInProof_45 (W.map f) (P.1.map f, P.2.map f) = (corollariesInProof_45 W P).map f := by
  simp [corollariesInProof_45, map_sub, map_mul, map_pow, map_ofNat]

private lemma algebraMapIdentity_168 {A : Type} [CommRing A] (g : A⟦X⟧ →ₐ[A] A⟦X⟧) (a : A) : g (C a) = C a := by
  have := g.commutes a
  simpa using this

private lemma hasSubstOfConstantCoeffZero_2 {A : Type} [CommRing A] {W : WeierstrassCurve A}
    {w₀ t : A⟦X⟧} (hw₀ : ConstantCoeffCondition W (X, w₀)) (ht : constantCoeff t = 0) :
    ConstantCoeffCondition W (t, w₀.subst t) := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  obtain ⟨-, h2, h3⟩ := hw₀
  refine ⟨ht, ?_, ?_⟩
  · exact constantCoeff_subst_eq_zero ht _ h2
  · have := congrArg (substAlgHom (R := A) hs) h3
    simp only [map_add, map_mul, map_pow, algebraMapIdentity_168, substAlgHom_X] at this
    rw [coe_substAlgHom] at this
    exact this

private lemma hasSubstOfConstantCoeffZeroEq {A : Type} [CommRing A] (W : WeierstrassCurve A)
    {w₀ t : A⟦X⟧} (ht : constantCoeff t = 0) :
    corollariesInProof_45 W (t, w₀.subst t) = (corollariesInProof_45 W (X, w₀)).subst t := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  have hg : ∀ f : A⟦X⟧, f.subst t = substAlgHom (R := A) hs f := fun f => by
    rw [coe_substAlgHom]
  rw [hg, hg]
  simp only [corollariesInProof_45, map_sub, map_mul, map_pow, map_one, map_ofNat, algebraMapIdentity_168, substAlgHom_X]

private lemma denDivisibility_7 {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : ¬ p ∣ (x / p).den)
    (hy : ¬ p ∣ (y / p).den) : ¬ p ∣ ((x + y) / p).den := by
  rw [add_div]
  intro h
  rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _)) with h | h
  exacts [hx h, hy h]

private lemma denDivisibility_8 {p : ℕ} (z : ℤ) {x : ℚ} (hx : ¬ p ∣ (x / p).den) :
    ¬ p ∣ ((z * x) / p).den := by
  rw [mul_div_assoc]
  intro h
  have := h.trans (Rat.mul_den_dvd _ _)
  simp only [Rat.den_intCast, one_mul] at this
  exact hx this

private lemma denDivisibility_10 {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ¬ p ∣ (((p : ℚ) ^ d / d) / p).den := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hp.one_lt.ne']
  obtain ⟨v, m, hm, hdm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hvImpl : v < d := by
    calc v < p ^ v := Nat.lt_pow_self hp.one_lt
      _ ≤ d := by rw [hdm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  obtain ⟨e, he⟩ : ∃ e, d = e + v + 1 := ⟨d - 1 - v, by omega⟩
  have key : ((p : ℚ) ^ d / d) / p = (((p ^ e : ℕ) : ℤ) : ℚ) / ((m : ℤ) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hCastNeZeroDistinct : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have hDLtQ : (d : ℚ) = (p : ℚ) ^ v * m := by exact_mod_cast hdm
    rw [hDLtQ]
    conv_lhs => rw [he]
    push_cast
    field_simp
    ring
  rw [key, ← Rat.divInt_eq_div]
  intro h
  have := (Int.natCast_dvd_natCast.mpr h).trans (Rat.den_dvd _ _)
  exact hm (Int.natCast_dvd_natCast.mp this)

private noncomputable def powerSeriesCoeff_9 (β : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((coeff (n - 1) β : ℤ) : ℚ) / n

private lemma derivativeEqCastRingHom (β : ℤ⟦X⟧) :
    derivative (powerSeriesCoeff_9 β) = β.map (Int.castRingHom ℚ) := by
  ext n
  rw [coeff_derivative, coeff_map]
  simp only [powerSeriesCoeff_9, coeff_mk, Nat.add_sub_cancel, eq_intCast]
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma constantCoeffEqZero_12 (β : ℤ⟦X⟧) :
    constantCoeff (powerSeriesCoeff_9 β) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [powerSeriesCoeff_9]

theorem dsimpCastRingHom : CorollariesCondition_115 := by
  intro hU W P φ p hp differentiableOnEqExp hdvd
  obtain ⟨t, w⟩ := P
  obtain ⟨hP, hConstantCoeffEqZero, hφ⟩ := differentiableOnEqExp
  dsimp only at hφ hdvd
  obtain ⟨w₀, hw₀, -⟩ := hU ℤ W X (by simp)
  set f := Int.castRingHom ℚ with hf
  have ht : constantCoeff t = 0 := hP.1
  have cardLeOfAddLeRight : constantCoeff (t.map f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ht,
      map_zero]
  have hs : HasSubst (t.map f) := HasSubst.of_constantCoeff_zero' cardLeOfAddLeRight
  have hMvPolynomialIdentity_19 : ConstantCoeffCondition (W.map f) (X, w₀.map f) := by
    simpa using coeffZeroEqConstantCoeffApplyCoeff f hw₀
  have hw : w.map f = (w₀.map f).subst (t.map f) :=
    (hU ℚ (W.map f) (t.map f) cardLeOfAddLeRight).unique (coeffZeroEqConstantCoeffApplyCoeff f hP) (hasSubstOfConstantCoeffZero_2 hMvPolynomialIdentity_19 cardLeOfAddLeRight)
  set u₀ := corollariesInProof_45 W (X, w₀)
  have minimalPeriodInProof : constantCoeff u₀ = ((1 : ℤˣ) : ℤ) := by
    simp [u₀, corollariesInProof_45, hw₀.2.1]
  set β := invOfUnit u₀ 1
  have hIsUnitIdentity_7 : u₀ * β = 1 := mul_invOfUnit u₀ 1 minimalPeriodInProof
  have hunit : corollariesInProof_45 (W.map f) (t.map f, w.map f) = (u₀.map f).subst (t.map f) := by
    rw [hw, hasSubstOfConstantCoeffZeroEq _ cardLeOfAddLeRight]
    congr 1
    simpa using mapSubMapMulEq f W (X, w₀)
  have hPolynomialIdentity_2 : (u₀.map f).subst (t.map f) * (β.map f).subst (t.map f) = 1 := by
    rw [← subst_mul hs, ← map_mul, hIsUnitIdentity_7, map_one]
    have := map_one (substAlgHom (R := ℚ) hs)
    rwa [coe_substAlgHom] at this
  have algebraMapCoordBlowupChartRing : φ = (powerSeriesCoeff_9 β).subst (t.map f) := by
    apply derivative.ext
    · rw [derivative_subst hs, derivativeEqCastRingHom, ← hf]
      rw [hunit] at hφ
      linear_combination (-derivative φ) * hPolynomialIdentity_2 + (β.map f).subst (t.map f) * hφ
    · rw [hConstantCoeffEqZero]
      exact (constantCoeff_subst_eq_zero cardLeOfAddLeRight _ (constantCoeffEqZero_12 β)).symm
  obtain ⟨s, htsImpl⟩ : ∃ s : ℤ⟦X⟧, t = C (p : ℤ) * s :=
    ⟨PowerSeries.mk fun n => coeff n t / p, by
      ext n
      rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hdvd n)]⟩
  intro n
  rw [algebraMapCoordBlowupChartRing, coeff_subst' hs]
  apply finsum_induction (fun q : ℚ => ¬ p ∣ (q / p).den)
  · simp [hp.one_lt.ne']
  · intro x y hx hy
    exact denDivisibility_7 hp hx hy
  · intro d
    have key : coeff d (powerSeriesCoeff_9 β) • coeff n (t.map f ^ d) =
        ((coeff (d - 1) β * coeff n (s ^ d) : ℤ) : ℚ) * ((p : ℚ) ^ d / d) := by
      rw [← map_pow, coeff_map, htsImpl, mul_pow, ← map_pow, coeff_C_mul]
      simp only [powerSeriesCoeff_9, coeff_mk, smul_eq_mul, hf, map_mul, map_pow, eq_intCast]
      push_cast
      ring
    rw [key]
    exact denDivisibility_8 _ (denDivisibility_10 hp d)

end Corollaries
