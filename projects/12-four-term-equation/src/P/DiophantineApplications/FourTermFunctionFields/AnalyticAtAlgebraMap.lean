import P.DiophantineApplications.FourTermFunctionFields.SubringIdentity

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem expIff {w : Valuation F Γ} {δ q : F → F} (ap : IsHomogeneousSubalgebraCondition 2 w δ) (fr : BoundMaxOfFnData w δ q) (n2Impl : (2 : F) ≠ 0) {g h c : F}
    (hg : g ≠ 0) (hh : h ≠ 0) {Y : Γ} (h1 : w (c * jjImpl D δ g h) ≤ Y) (h2 : w (c * subringIdentity D g) ≤ Y) (h3 : w (c * subringIdentity D h) ≤ Y) :
    w (c ^ 2 * natDegreeIdentity D δ q (-g) h) ≤ Y ^ 2 := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [n2Impl, hg])), map_mul]; simpa using this
  have b : ∀ a, a ≠ 0 → w (q a / a ^ 2) ≤ 1 := fun a ha => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  have e : c ^ 2 * natDegreeIdentity D δ q (-g) h = (c * jjImpl D δ g h - (δ g + δ (-g)) / (2 * g) * (c * subringIdentity D h)) ^ 2 +
      q (-g) / (-g) ^ 2 * (c * subringIdentity D h) ^ 2 + q h / h ^ 2 * (c * subringIdentity D g) ^ 2 + c * subringIdentity D g * (c * subringIdentity D h) := by
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity, map_neg]; field_simp; ring
  have p : ∀ a, w a ≤ Y → w (a ^ 2) ≤ Y ^ 2 := fun a ha => by rw [map_pow]; exact pow_le_pow_left₀ zero_le' ha 2
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (p _ (w.map_sub_le h1 ?_)) ?_) ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' r).trans h3
  · exact (mul_le_of_le_one_left' (b _ (neg_ne_zero.2 hg))).trans (p _ h3)
  · exact (mul_le_of_le_one_left' (b _ hh)).trans (p _ h2)
  · rw [sq]; exact mul_le_mul' h2 h3

theorem analyticAtAlgebraMap (hD : SubmonoidEndNonnegativeCondition) : LocValCondition := by
  rintro ⟨-, hS, -, hN, -⟩ K F _ _ _ _ _ D u s w δ q h2 ap fr analyticAtInProof l1 ⟨σ, E, hValueNonneg_29, hBoundedDegreeIdentity_2, matrixZModEqEval⟩
  have subIsSymm := hS K F D u s w δ q h2 ap fr
  have n2Impl : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  obtain ⟨-, -, primrecGtUnpair, wittVector⟩ := (maxIdentityTransEqLt s (w.map_add_lt analyticAtInProof l1)).resolve_left fun c => analyticAtInProof.ne c.1
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have hMapDivIdentity_8 : w (u 3 / u 2) = 1 := by rw [map_div₀, wittVector.trans primrecGtUnpair.symm, div_self (pos v2).ne']
  have hSuccAboveIdentity := lt v2 (primrecGtUnpair ▸ analyticAtInProof)
  have factorialBound : ∀ {a b : F}, w a < maxCoordinateValuation w u → w b = maxCoordinateValuation w u → w (a + b) = maxCoordinateValuation w u := fun ha hb =>
    (w.map_add_eq_of_lt_right (hb ▸ ha)).trans hb
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ dEqAdd D w δ u → isUnitIffEval w u G < dEqAdd D w δ u :=
    fun e hf hk => by
      rw [isUnitIffEval, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 subIsSymm.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have valuationIdentity_7 : ∀ G, isUnitIffEval w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := prodIdentity_10 w u 1
  have R : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 ≤ dEqAdd D w δ u := by
    by_cases z : pairedWronskianRatio D w u < maxWronskianRatio D w u
    · rw [subIsSymm.2.2 z]; exact le_max_of_le_left (le_max_left _ _)
    have nz : ¬ NonnegativeMaxNonnegativeCondition D w u := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (s.cardLeFactorial (Equiv.swap 1 i.succ)) w (by rw [unfoldProdCongrEq]; exact hi)).1
      rw [maxIdentityEq] at this
      fin_cases i
      · exact z (by rw [toFunInvFun, pairedWronskianRatio, unfoldValuationEq, unfoldValuationEq] at hi; exact hi)
      · exact this.ne (factorialBound analyticAtInProof primrecGtUnpair)
      · exact this.ne (factorialBound analyticAtInProof wittVector)
    have : pairedWronskianRatio D w u ≤ maxWronskianRatio D w u := max_le (leSupMemUnivLe_3 _ _ _ _) (leSupMemUnivLe_3 _ _ _ _)
    calc _ ≤ (maxWronskianRatio D w u * maxWronskianRatio D w u) ^ 7 := by gcongr
      _ = maxWronskianRatio D w u ^ 14 := by rw [← sq, ← pow_mul]
      _ ≤ dEqAdd D w δ u := by rw [dEqAdd, dif_neg nz]; exact pow_le_pow_left₀ zero_le' (le_max_left _ _) _
  have R' : ∀ i j k l, pp D w u k l ≤ pairedWronskianRatio D w u → w (analyticAtIdentity D u i j 3 * analyticAtIdentity D u k l 3) ^ 7 ≤ dEqAdd D w δ u := fun i j k l h =>
    le_trans (by rw [map_mul, ← unfoldMapPowEq wittVector, ← unfoldMapPowEq wittVector]; gcongr; exact leSupMemUnivLe_3 _ _ _ _) R
  suffices h : ∃ E' M, GamEquivCondition D w δ q u E' ∧ isUnitIffEval w u (E' - M) < dEqAdd D w δ u ∧
      w M = w (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 2) by
    obtain ⟨E', M, i', c, m⟩ := h
    have a := (((hN K F D u s w δ q h2 ap fr).2 E' i').2 σ E hValueNonneg_29 hBoundedDegreeIdentity_2).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_iff.2 subIsSymm.1) (pow_lt_one₀ zero_le' h2 (by norm_num)))
    rw [prodIdentity_10, hValueNonneg_29] at matrixZModEqEval
    rw [valuationIdentity_7] at a c
    rw [← w.map_eq_of_sub_lt (aLtB (a.trans_eq matrixZModEqEval.symm))] at matrixZModEqEval
    rw [Valuation.map_sub_swap] at c
    rw [← w.map_eq_of_sub_lt (aLtB (c.trans_eq matrixZModEqEval.symm)), m, ← valuationIdentity_7, isUnitIffEval,
      show (∏ i, u i) ^ 2 * (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 2) ^ 7 / u 0 =
        (u 3 / u 2) ^ 5 * (analyticAtIdentity D u 0 1 3 * analyticAtIdentity D u 1 3 3) by
          rw [P]; unfold analyticAtIdentity; generalize subringIdentity D (u 1 / u 3) = x; generalize subringIdentity D (u 0 / u 1) = y; field_simp,
      map_mul, map_pow, hMapDivIdentity_8, one_pow, one_mul, map_mul] at matrixZModEqEval
    rwa [unfoldMapPowEq wittVector, unfoldMapPowEq wittVector]
  obtain ⟨oneMemPow, powBoundInProof⟩ := s.subringIdentityIdentity_17
  by_cases N : CondSuccCondition D w u
  · have hValuePos_27 := s.off 0 1 (by decide)
    have hPermIdentity : w (u 0) = w (u 1) := withLpIdentity (by rw [add_comm]; exact N.2.1)
    have powBoundInProof_69 : w (u 1 / u 0) = 1 := by rw [map_div₀, hPermIdentity, div_self (pos v1).ne']
    have rangeLeStar : (u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3) =
        (u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3) + u 0 * subringIdentity D (u 0 / u 1) / u 3 := by
      rw [subringIdentityIdentity_6 hValuePos_27 v3, subringIdentityIdentity_6 v1 v3, subringIdentityIdentity_6 v0 v1, map_add]; field_simp; ring
    have b1Impl : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.castAddEqV
    have on : subringIdentity D (-(u 1 / u 3)) = subringIdentity D (u 1 / u 3) := by simp [subringIdentity, neg_div_neg_eq]
    refine ⟨_, u 3 / u 2 * (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 2), .inl ⟨N, rfl⟩, ?_, by rw [map_mul, hMapDivIdentity_8, one_mul]⟩
    have e : gam_3 D δ q u / u 0 - u 3 / u 2 * (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 2) =
        ((u 0 + u 1) / u 3) ^ 2 * natDegreeIdentity D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
      simp only [gam_3, neg_div, b1Impl, on]
      rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, rangeLeStar]
      generalize natDegreeIdentity D δ q _ _ = f; generalize subringIdentity D (u 1 / u 3) = x; generalize subringIdentity D (u 0 / u 1) = y
      field_simp; ring
    have Z := subIsSymm.2.2 N.1
    have key : ∀ y : F, isUnitIffEval w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < dEqAdd D w δ u → w (u 1 * nonnegativeMaxNonnegative D δ u) ≤ w y →
        w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3)) ≤ w y → w (u 0 * subringIdentity D (u 0 / u 1) / u 3) ≤ w y →
        isUnitIffEval w u (gam_3 D δ q u / u 0 - u 3 / u 2 * (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 2)) < dEqAdd D w δ u := fun y h a b c => by
      have := expIff (D := D) ap fr n2Impl (div_ne_zero v1 v3) (div_ne_zero hValuePos_27 v3) (c := (u 0 + u 1) / u 3)
        (by convert a using 2; unfold nonnegativeMaxNonnegative; generalize jjImpl D δ _ _ = j; field_simp) b (rangeLeStar ▸ w.map_add_le b c)
      refine lt_of_le_of_lt ?_ h
      rw [e, valuationIdentity_7, valuationIdentity_7, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
    have k1Impl := key (u 1 * nonnegativeMaxNonnegative D δ u) (small (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
      (k := ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize nonnegativeMaxNonnegative D δ u = j; field_simp)
      (by simp only [map_mul, map_pow, powBoundInProof_69, hMapDivIdentity_8, one_pow, mul_one]; exact pow_lt_one₀ zero_le' hSuccAboveIdentity (by norm_num))
      (by rw [Z, map_pow, ← pow_mul, map_mul, map_pow w (u 3), wittVector]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          rw [maxNonnegative, if_pos N])) le_rfl
    have k2Impl := key ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))
      (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
      (k := ((u 0 + u 1) / u 3) ^ 7 * analyticAtIdentity D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
      (by rw [P]; unfold analyticAtIdentity; generalize subringIdentity D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
      (by simp only [map_mul, map_pow, powBoundInProof_69, hMapDivIdentity_8, one_pow, mul_one]
          exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
      (by rw [Z]
          refine le_max_of_le_left (le_max_of_le_right ?_)
          rw [smallerPairValuationRatio, hPermIdentity, primrecGtUnpair, wittVector, max_self, max_self, min_eq_left l1.le, map_div₀, map_mul, map_pow, map_pow, map_pow,
            map_div₀, map_div₀, wittVector, ← unfoldMapPowEq wittVector]
          have := leSupMemUnivLe_3 (D := D) w u 1 3
          refine pow_le_pow_left₀ zero_le' ?_ 7
          rw [div_eq_mul_inv, div_eq_mul_inv (_ * maxWronskianRatio D w u ^ 2)]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
    have k3 := key (u 0 * subringIdentity D (u 0 / u 1) / u 3) (small (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
      (k := analyticAtIdentity D u 0 1 3 * analyticAtIdentity D u 0 1 3) (by rw [P]; unfold analyticAtIdentity; generalize subringIdentity D (u 0 / u 1) = x; field_simp)
      (by simp only [map_mul, map_pow, hMapDivIdentity_8, one_pow, mul_one]; exact pow_lt_one₀ zero_le' hSuccAboveIdentity (by norm_num))
      (R' 0 1 0 1 (le_max_left _ _)))
    by_contra c
    have c1 := fun a b => c (k1Impl a b); have c2 := fun a b => c (k2Impl a le_rfl b); have c3Impl := fun a b => c (k3 a b le_rfl)
    generalize w (u 1 * nonnegativeMaxNonnegative D δ u) = x at c1 c2 c3Impl
    generalize w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3)) = y at c1 c2 c3Impl
    generalize w (u 0 * subringIdentity D (u 0 / u 1) / u 3) = z at c1 c2 c3Impl
    rcases le_total x y with a | a
    · exact (le_total z y).elim (c2 a) fun b => c3Impl (a.trans b) b
    · exact (le_total z x).elim (c1 a) fun b => c3Impl b (a.trans b)
  · have t0 : toFunInvFun 0 u = u := by ext i; simp [toFunInvFun]
    have i2Impl : GamEquivCondition D w δ q (u ∘ Equiv.swap 0 2) (prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2) := by
      refine .inr ⟨fun i c => ?_,    .inl ⟨by rw [maxIdentityEq]; exact primrecGtUnpair, rfl⟩⟩
      fin_cases i
      · exact absurd (show w (u 2    + u 1) < w (u 1) from c.2.1) (by rw [add_comm, factorialBound l1 primrecGtUnpair]; exact l1.not_gt)
      · exact absurd (show w (u 2    + u 0) < w (u 0) from c.2.1) (by rw [add_comm, factorialBound analyticAtInProof primrecGtUnpair]; exact analyticAtInProof.not_gt)
      · obtain ⟨a, b, c⟩ := c
        have e : w (u 0 + u 1) = w   (u 2 + u 3) := by
          rw [show u 0 + u 1 = -(u   2 + u 3) by linear_combination s.castAddEqV, w.map_neg]
        rw [toFunInvFun, unfoldProdCongrEq, unfoldProdCongrEq, pairedWronskianRatio, unfoldValuationEq, unfoldValuationEq, unfoldValuationEq, unfoldValuationEq, max_comm] at a
        exact N ⟨a, e.trans_lt c,    e.trans_lt b⟩
    have b2Impl := ((hN K F D _ (s.cardLeFactorial _) w δ q h2 ap fr).2 _ i2Impl).1
    rw [subIsSymm.2.1, isUnitIffEval, show ∏ i, (u ∘ Equiv.swap 0 2) i = ∏ i, u i from Equiv.prod_comp _ u] at b2Impl
    refine ⟨_, _, .inr ⟨fun i c =>   ?_, .inr ⟨analyticAtInProof, primrecGtUnpair, wittVector, rfl⟩⟩, ?_, rfl⟩
    · fin_cases i
      · exact N (t0 ▸ c)
      · exact (show w (u 0 + u 2)    < w (u 2) from c.2.1).ne ((factorialBound analyticAtInProof primrecGtUnpair).trans primrecGtUnpair.symm)
      · exact (show w (u 0 + u 3)    < w (u 3) from c.2.1).ne ((factorialBound analyticAtInProof wittVector).trans wittVector.symm)
    refine (maxBound_6 w u 1 _ (subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3) / u 2)).trans_lt (max_lt ?_ ?_)
    · refine small (f := (u 0 / u    2) ^ 6) ?_ (by rw [map_pow]; exact pow_lt_one₀ zero_le' hSuccAboveIdentity (by norm_num)) b2Impl
      rw [gam, show (u ∘ Equiv.swap 0 2) 0 = u 2 from rfl]
      generalize prodMemF D δ q _ = H
      rw [show ∀ x y z : F, u 0 *    H / u 2 ^ 2 + x * (y + z) / u 2 - x * y / u 2 - x * z / u 2 = u 0 * H / u 2 ^ 2 from
        fun _ _ _ => by ring]
      field_simp
    · refine small (f := u 0 / u 2   * (u 1 / u 2) * (u 3 / u 2) ^ 4) ?_ ?_ (R' 1 3 2 3 (le_max_right _ _))
      · rw [P]; unfold analyticAtIdentity; generalize subringIdentity D (u 1 / u 3) = x; generalize subringIdentity D (u 2 / u 3) = y; field_simp
      · rw [map_mul, map_pow, hMapDivIdentity_8, one_pow, mul_one, map_mul]
        exact (mul_le_of_le_one_right' (lt v2 (primrecGtUnpair ▸ l1)).le).trans_lt hSuccAboveIdentity

end Arithmetic.LevelSeven
