module
public import P.FaltingsHeightBounds.HeightConjectureDefs.ArithmeticAbelianHeightsCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open IsDedekindDomain NumberField MvPolynomial

section NumberFieldHeightOneSpectrum_9

variable {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
  {n : ℕ} {u : Fin n → K'} {w' : HeightOneSpectrum (𝓞 L')}

private theorem valuationLeOne_49 {q c : L'} (hq0Impl : q ≠ 0)
    (hq : w'.valuation L' q < 1) (hc : c ≠ 0) :
    ∃ N : ℕ, ∀ m, N ≤ m → w'.valuation L' (q ^ m * c) ≤ 1 := by
  have polynomialAeval_26 : w'.valuation L' q ≠ 0 := (Valuation.ne_zero_iff _).2 hq0Impl
  have hvc : w'.valuation L' c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  set a := WithZero.log (w'.valuation L' q)
  set b := WithZero.log (w'.valuation L' c)
  have ha : a < 0 := by
    rw [← WithZero.exp_log polynomialAeval_26, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hq
    exact hq
  refine ⟨b.toNat, fun m hm => ?_⟩
  rw [map_mul, map_pow, ← WithZero.exp_log polynomialAeval_26, ← WithZero.exp_log hvc, ← WithZero.exp_nsmul,
    ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  have h1 : (b.toNat : ℤ) ≤ m := by exact_mod_cast hm
  have h2 : b ≤ b.toNat := Int.self_le_toNat b
  rw [nsmul_eq_mul]
  nlinarith

private theorem valuationBound_123 {q c : L'} (hq0Impl : q ≠ 0) (hc0 : c ≠ 0)
    (hc : w'.valuation L' c < 1) : ∃ k : ℕ, w'.valuation L' (c ^ k) ≤ w'.valuation L' q := by
  have polynomialAeval_26 : w'.valuation L' q ≠ 0 := (Valuation.ne_zero_iff _).2 hq0Impl
  have hvc : w'.valuation L' c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  set a := WithZero.log (w'.valuation L' q)
  set b := WithZero.log (w'.valuation L' c)
  have hb : b < 0 := by
    rw [← WithZero.exp_log hvc, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hc
    exact hc
  refine ⟨(-a).toNat, ?_⟩
  rw [map_pow, ← WithZero.exp_log polynomialAeval_26, ← WithZero.exp_log hvc, ← WithZero.exp_nsmul,
    WithZero.exp_le_exp, nsmul_eq_mul]
  have h2 : -a ≤ (-a).toNat := Int.self_le_toNat _
  have h3 : (0 : ℤ) ≤ (-a).toNat := by positivity
  nlinarith

variable (u w') in
private def mvPolynomialValuation_2 :
    MvPolynomial (Fin n) (w'.valuation L').valuationSubring →+* K' :=
  (aeval u).toRingHom.comp (MvPolynomial.map (algebraMap (w'.valuation L').valuationSubring L'))

variable (w') in
private def mvPolynomialValuation :
    MvPolynomial (Fin n) (w'.valuation L').valuationSubring →+*
      MvPolynomial (Fin n) (IsLocalRing.ResidueField (w'.valuation L').valuationSubring) :=
  MvPolynomial.map (IsLocalRing.residue _)

private theorem aevalIdentity_638
    (f : MvPolynomial (Fin n) (w'.valuation L').valuationSubring) :
    mvPolynomialValuation_2 u w' f =
      aeval u (MvPolynomial.map (algebraMap (w'.valuation L').valuationSubring L') f) := rfl

private theorem valuationMembership_6 (hu : AlgebraicIndependent L' u) :
    ∃ O : ValuationSubring K', ∀ f, mvPolynomialValuation_2 u w' f ∈ O ∧
      (mvPolynomialValuation w' f = 0 ↔ O.valuation (mvPolynomialValuation_2 u w' f) < 1) := by
  classical
  set φ := mvPolynomialValuation_2 u w'
  have hinj : Function.Injective φ := by
    intro a b h
    exact MvPolynomial.map_injective _ Subtype.val_injective
      ((algebraicIndependent_iff_injective_aeval.1 hu) h)
  let e := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let P : Ideal φ.range := (RingHom.ker (mvPolynomialValuation w')).comap e.symm.toRingHom
  have : (RingHom.ker (mvPolynomialValuation w' (n := n))).IsPrime := RingHom.ker_isPrime _
  have : P.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨O, hle, hloc⟩ := (LocalSubring.ofPrime φ.range P).exists_le_valuationSubring
  refine ⟨O, fun f => ?_⟩
  have hP : e f ∈ P ↔ mvPolynomialValuation w' f = 0 := by
    simp [P, RingHom.mem_ker]
  let b : (LocalSubring.ofPrime φ.range P).toSubring := algebraMap φ.range _ (e f)
  let c := Subring.inclusion hle b
  have hc : (c : K') = φ f := rfl
  have hmem : φ f ∈ O := hc ▸ c.2
  refine ⟨hmem, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hb : b ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).2 (hP.2 h)
    have hcu : ¬ IsUnit c := fun hu' => hb (isUnit_of_map_unit (Subring.inclusion hle) b hu')
    exact (O.valuation_lt_one_iff ⟨φ f, hmem⟩).1 hcu
  · by_contra h0
    have hbu : IsUnit b :=
      IsLocalization.map_units (M := P.primeCompl) _ ⟨e f, fun h' => h0 (hP.1 h')⟩
    have hcu : IsUnit (⟨φ f, hmem⟩ : O) := hbu.map (Subring.inclusion hle)
    exact (lt_irrefl _) (((O.valuation_eq_one_iff _).1 hcu) ▸ h)


private theorem algebraMapIffValuation_3 {O : ValuationSubring K'}
    (hO : ∀ f, mvPolynomialValuation_2 u w' f ∈ O ∧
      (mvPolynomialValuation w' f = 0 ↔ O.valuation (mvPolynomialValuation_2 u w' f) < 1)) (c : L') :
    algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1 := by
  constructor
  · intro hc
    by_contra hlt
    push Not at hlt
    have hc0 : c ≠ 0 := by rintro rfl; simp at hlt
    have hinv : w'.valuation L' c⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ hlt.le
    let a : (w'.valuation L').valuationSubring := ⟨c⁻¹, hinv⟩
    have hmax : IsLocalRing.residue _ a = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hunit
      obtain ⟨b, hb⟩ := hunit.exists_right_inv
      have hb' : c⁻¹ * (b : L') = 1 := congrArg Subtype.val hb
      have hbc : (b : L') = c := by
        have := congrArg (c * ·) hb'
        simpa [← mul_assoc, hc0] using this
      have hb1 : w'.valuation L' (b : L') ≤ 1 := b.2
      rw [hbc] at hb1
      exact absurd hlt (not_lt.2 hb1)
    have hred : mvPolynomialValuation w' (C a : MvPolynomial (Fin n) _) = 0 := by
      simp [mvPolynomialValuation, hmax]
    have hlt' := (hO (C a)).2.1 hred
    have heval : mvPolynomialValuation_2 u w' (C a) = algebraMap L' K' c⁻¹ := by
      simp [aevalIdentity_638, a]
    rw [heval] at hlt'
    have h1 : O.valuation (algebraMap L' K' c) ≤ 1 := (O.valuation_le_one_iff _).2 hc
    have hprodImpl : O.valuation (algebraMap L' K' c) * O.valuation (algebraMap L' K' c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
    have : O.valuation (algebraMap L' K' c) * O.valuation (algebraMap L' K' c⁻¹) ≤
        1 * O.valuation (algebraMap L' K' c⁻¹) := by gcongr
    rw [hprodImpl, one_mul] at this
    exact absurd hlt' (not_lt.2 this)
  · intro hc
    simpa [aevalIdentity_638] using
      (hO (C (⟨c, hc⟩ : (w'.valuation L').valuationSubring))).1

private theorem valuationIff_86 {O : ValuationSubring K'}
    (hO : ∀ f, mvPolynomialValuation_2 u w' f ∈ O ∧
      (mvPolynomialValuation w' f = 0 ↔ O.valuation (mvPolynomialValuation_2 u w' f) < 1)) (a b : L') :
    O.valuation (algebraMap L' K' a) ≤ O.valuation (algebraMap L' K' b) ↔
      w'.valuation L' a ≤ w'.valuation L' b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have h1 : 0 < O.valuation (algebraMap L' K' b) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hb
  have h2 : 0 < w'.valuation L' b := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hb
  rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
    O.valuation_le_one_iff, algebraMapIffValuation_3 hO]

private theorem coeffNeValuation {O : ValuationSubring K'}
    (hO : ∀ f, mvPolynomialValuation_2 u w' f ∈ O ∧
      (mvPolynomialValuation w' f = 0 ↔ O.valuation (mvPolynomialValuation_2 u w' f) < 1))
    {P : MvPolynomial (Fin n) L'} (hP : P ≠ 0) :
    ∃ d, P.coeff d ≠ 0 ∧
      (∀ d', w'.valuation L' (P.coeff d') ≤ w'.valuation L' (P.coeff d)) ∧
      O.valuation (aeval u P) = O.valuation (algebraMap L' K' (P.coeff d)) := by
  classical
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w'.valuation L' (P.coeff d))
    (Finset.nonempty_iff_ne_empty.2 (by simpa using hP))
  have hd0Impl : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hallImpl : ∀ d', w'.valuation L' (P.coeff d') ≤ w'.valuation L' (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]; exact zero_le
  refine ⟨d, hd0Impl, hallImpl, ?_⟩
  set Q := C (P.coeff d)⁻¹ * P with hQEqAdd
  have hValuationPolynomial : w'.valuation L' (P.coeff d) ≠ 0 := (Valuation.ne_zero_iff _).2 hd0Impl
  have hQ : ∀ d', w'.valuation L' (Q.coeff d') ≤ 1 := by
    intro d'
    rw [hQEqAdd, MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 hValuationPolynomial)]
    exact hallImpl d'
  obtain ⟨f, hf⟩ : Q ∈ Set.range
      (MvPolynomial.map (algebraMap (w'.valuation L').valuationSubring L')) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d', -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, hQ d'⟩, rfl⟩
  have hred : mvPolynomialValuation w' f ≠ 0 := by
    intro h
    have hcoeff : f.coeff d = 1 := by
      apply Subtype.val_injective
      have := congrArg (fun p => p.coeff d) hf
      rw [MvPolynomial.coeff_map] at this
      simpa [Q, MvPolynomial.coeff_C_mul, hd0Impl] using this
    have := congrArg (fun p => p.coeff d) h
    simp [mvPolynomialValuation, MvPolynomial.coeff_map, hcoeff] at this
  have honeImpl : O.valuation (mvPolynomialValuation_2 u w' f) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (hO f).1) (not_lt.1 (mt (hO f).2.2 hred))
  rw [aevalIdentity_638, hf, hQEqAdd, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀,
    inv_mul_eq_one₀ (by simpa using hd0Impl)] at honeImpl
  exact honeImpl.symm

private theorem eqOrNeValuationLeOneIff {O : ValuationSubring K'}
    (hO : ∀ f, mvPolynomialValuation_2 u w' f ∈ O ∧
      (mvPolynomialValuation w' f = 0 ↔ O.valuation (mvPolynomialValuation_2 u w' f) < 1)) :
    MvPolynomialAevalCondition_9 w' u O := by
  intro P
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  obtain ⟨d, -, hallImpl, hvImpl⟩ := coeffNeValuation hO hP
  rw [← O.valuation_le_one_iff, hvImpl, O.valuation_le_one_iff, algebraMapIffValuation_3 hO]
  exact ⟨fun h d' => (hallImpl d').trans h, fun h => h d⟩

private theorem valuationIdentity_135 {O : ValuationSubring K'}
    (hO : ∀ f, mvPolynomialValuation_2 u w' f ∈ O ∧
      (mvPolynomialValuation w' f = 0 ↔ O.valuation (mvPolynomialValuation_2 u w' f) < 1)) {y : K'}
    (hy : y ∈ IntermediateField.adjoin L' (Set.range u)) :
    ∃ c : L', O.valuation y = O.valuation (algebraMap L' K' c) := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨0, by simp⟩
  rcases eq_or_ne Q 0 with rfl | hQ
  · exact ⟨0, by simp⟩
  obtain ⟨d, -, -, hvImpl⟩ := coeffNeValuation hO hP
  obtain ⟨d', -, -, hv'⟩ := coeffNeValuation hO hQ
  refine ⟨P.coeff d / Q.coeff d', ?_⟩
  change O.valuation (aeval u P / aeval u Q) = _
  rw [map_div₀, map_div₀, map_div₀, hvImpl, hv']

omit [NumberField L'] in
private theorem valuationDistinct_17 (O : ValuationSubring K')
    (F : IntermediateField L' K') [Algebra.IsAlgebraic F K'] {x : K'} (hx : x ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ ∃ y ∈ F, O.valuation x ^ e = O.valuation y := by
  classical
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  set t : ℕ → K' := fun i => (p.coeff i : K') * x ^ i with ht
  have hsum : ∑ i ∈ p.support, t i = 0 := by
    simpa [t, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hpx
  have key : ∀ i j, i < j → p.coeff j ≠ 0 → O.valuation (t i) = O.valuation (t j) →
      ∃ e : ℕ, 0 < e ∧ ∃ y ∈ F, O.valuation x ^ e = O.valuation y := by
    intro i j hij hj h
    refine ⟨j - i, Nat.sub_pos_of_lt hij, (p.coeff i : K') / (p.coeff j : K'),
      div_mem (p.coeff i).2 (p.coeff j).2, ?_⟩
    simp only [t, map_mul, map_pow] at h
    have hxi : O.valuation x ^ i ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx)
    have hcj : O.valuation (p.coeff j : K') ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (by simpa using hj)
    have hsplit : O.valuation x ^ j = O.valuation x ^ i * O.valuation x ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hij.le]
    rw [hsplit] at h
    rw [map_div₀, eq_div_iff hcj]
    apply mul_right_cancel₀ hxi
    rw [h]
    ac_rfl
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image (fun i => O.valuation (t i))
    (Polynomial.support_nonempty.2 hp0)
  have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have hti : O.valuation (t i) ≠ 0 := by
    simp only [t, map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 (by simpa using hci))
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx))
  obtain ⟨j, hj, hji, hveq⟩ :
      ∃ j ∈ p.support, j ≠ i ∧ O.valuation (t j) = O.valuation (t i) := by
    by_contra hNeInProof
    push Not at hNeInProof
    have hsum' := Valuation.map_sum_eq_of_lt O.valuation (f := t) hi (fun j hj => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
      exact lt_of_le_of_ne (hmax j hj.1) (hNeInProof j hj.1 hj.2))
    rw [hsum, map_zero] at hsum'
    exact hti hsum'.symm
  rcases lt_or_gt_of_ne hji with h | h
  · exact key j i h hci hveq
  · exact key i j h (Polynomial.mem_support_iff.1 hj) hveq.symm

end NumberFieldHeightOneSpectrum_9

theorem valuationMembershipValuation : NumberFieldHeightOneSpectrum_9 := by
  intro L' K' _ _ _ _ n u w' hu halg
  obtain ⟨O, hO⟩ := valuationMembership_6 (w' := w') hu
  have hvalImpl : ∀ x : K', x ≠ 0 → ∃ e : ℕ, 0 < e ∧ ∃ c : L', c ≠ 0 ∧
      O.valuation x ^ e = O.valuation (algebraMap L' K' c) := by
    intro x hx
    obtain ⟨e, he, y, hy, hxy⟩ :=
      valuationDistinct_17 O (IntermediateField.adjoin L' (Set.range u)) hx
    obtain ⟨c, hc⟩ := valuationIdentity_135 hO hy
    refine ⟨e, he, c, ?_, hxy.trans hc⟩
    rintro rfl
    rw [hc, map_zero, map_zero] at hxy
    exact hx ((Valuation.zero_iff _).1 ((pow_eq_zero_iff he.ne').1 hxy))
  refine ⟨O, eqOrNeValuationLeOneIff hO, algebraMapIffValuation_3 hO,
    fun q hq0Impl hq1Impl => ⟨fun x => ?_, fun x hx levelInProof_20 => ?_⟩⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    obtain ⟨e, he, c, hc0, hxc⟩ := hvalImpl x hx
    obtain ⟨N, hN⟩ := valuationLeOne_49 hq0Impl hq1Impl hc0
    refine ⟨N, ?_⟩
    have hpowImpl : O.valuation (algebraMap L' K' (q ^ N) * x) ^ e =
        O.valuation (algebraMap L' K' (q ^ (N * e) * c)) := by
      simp only [map_mul, map_pow, mul_pow, hxc, pow_mul]
    rw [← O.valuation_le_one_iff, ← pow_le_one_iff he.ne', hpowImpl, O.valuation_le_one_iff,
      algebraMapIffValuation_3 hO]
    exact hN _ (Nat.le_mul_of_pos_right N he)
  · have hx0 : x ≠ 0 := by rintro rfl; simp at levelInProof_20
    have hlt : O.valuation x < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hx) (fun h1 => levelInProof_20 ?_)
      rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
    obtain ⟨e, he, c, hc0, hxc⟩ := hvalImpl x hx0
    have hc1 : w'.valuation L' c < 1 := by
      by_contra h
      push Not at h
      have h' := (valuationIff_86   hO 1 c).2 (by rwa [map_one])
      rw [map_one, map_one, ← hxc] at h'
      exact absurd (pow_lt_one₀ zero_le hlt he.ne') (not_lt.2 h')
    obtain ⟨k, hk⟩ := valuationBound_123 hq0Impl hc0 hc1
    refine ⟨e * k, ?_⟩
    have hpos : 0 < O.valuation (algebraMap L' K' q) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hq0Impl
    have hpowImpl : O.valuation (x ^ (e * k)) = O.valuation (algebraMap L' K' (c ^ k)) := by
      rw [map_pow, pow_mul, hxc, map_pow, map_pow]
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ hpos, hpowImpl,
      valuationIff_86               hO]
    exact hk

end Arithmetic.AbelianHeights
