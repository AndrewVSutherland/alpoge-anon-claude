import P.DiophantineApplications.FourTermFunctionFields.AnalyticAtAlgebraMap

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem addMembership_21 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : u i + u j ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

theorem valuationEqOne_39 [IsAlgClosed K] [CharZero K] (hS : EquivPermCondition_2) {u : Fin 4 → F} (s : SubMatrixRelEqCases D u) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : IsHomogeneousSubalgebraCondition 2 w δ) (fr : BoundMaxOfFnData w δ q) (N : CondSuccCondition D w u) (un : ∀ i, w (u i) = maxCoordinateValuation w u)
    (hX : dEqAdd D w δ u < maxWronskianRatio D w u ^ 14) :
    isUnitIffEval w u (gam_3 D δ q u / u 0 - u 3 / u 2 * (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 2)) < dEqAdd D w δ u := by
  have subIsSymm := hS K F D u s w δ q h2 ap fr
  have n2Impl : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have primrecGtUnpair := un 2; have wittVector := un 3
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have hMapDivIdentity_8 : w (u 3 / u 2) = 1 := by rw [map_div₀, wittVector.trans primrecGtUnpair.symm, div_self (pos v2).ne']
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ dEqAdd D w δ u → isUnitIffEval w u G < dEqAdd D w δ u :=
    fun e hf hk => by
      rw [isUnitIffEval, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 subIsSymm.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have valuationIdentity_7 : ∀ G, isUnitIffEval w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := prodIdentity_10 w u 1
  have hValuePos_27 := s.off 0 1 (by decide)
  have hPermIdentity : w (u 0) = w (u 1) := withLpIdentity (by rw [add_comm]; exact N.2.1)
  have powBoundInProof_69 : w (u 1 / u 0) = 1 := by rw [map_div₀, hPermIdentity, div_self (pos v1).ne']
  have rangeLeStar : (u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3) + u 0 * subringIdentity D (u 0 / u 1) / u 3 := by
    rw [subringIdentityIdentity_6 hValuePos_27 v3, subringIdentityIdentity_6 v1 v3, subringIdentityIdentity_6 v0 v1, map_add]; field_simp; ring
  have b1Impl : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.castAddEqV
  have on : subringIdentity D (-(u 1 / u 3)) = subringIdentity D (u 1 / u 3) := by simp [subringIdentity, neg_div_neg_eq]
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
  have hMapDivIdentity_11 : w (u 0 / u 2) = 1 := by rw [map_div₀, (un 0).trans primrecGtUnpair.symm, div_self (pos v2).ne']
  have one : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f = 1 → w k ^ 7 < dEqAdd D w δ u →
      isUnitIffEval w u G < dEqAdd D w δ u := fun e hf hk => by rwa [isUnitIffEval, e, map_mul, hf, one_mul]
  have completionIdentity : ∀ {a e : Γ} (i j : ℕ), a < e → e ^ (i + 1) * a ^ (j + 1) ≤ dEqAdd D w δ u →
      a ^ (i + 1) * a ^ (j + 1) < dEqAdd D w δ u := fun {a e} i j h c => by
    rcases eq_or_ne a 0 with rfl | n
    · simpa [zero_lt_iff] using subIsSymm.1
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le' (by omega)) (pow_pos (zero_lt_iff.2 n) _)).trans_le c
  have k1Impl := key (u 1 * nonnegativeMaxNonnegative D δ u) (one (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
    (k := ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize nonnegativeMaxNonnegative D δ u = j; field_simp)
    (by simp only [map_mul, map_pow, powBoundInProof_69, hMapDivIdentity_8, hMapDivIdentity_11, one_pow, mul_one])
    (by have j : w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u 3 ^ 3) = maxNonnegative D w δ u := by
          rw [maxNonnegative, if_pos N, map_mul, map_pow w (u 3), wittVector]
        have a : maxNonnegative D w δ u ^ 14 ≤ dEqAdd D w δ u := Z ▸ le_max_of_le_right (le_max_right _ _)
        have b : (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8 ≤ dEqAdd D w δ u := Z ▸ le_max_of_le_right (le_max_left _ _)
        rw [smallerPairValuationRatio, un 0, un 1, primrecGtUnpair, wittVector, max_self, min_self, div_self (wittVector ▸ (pos v3).ne'), one_mul] at b
        rw [map_pow, j, ← pow_mul, show 2 * 7 = 6 + 8 from rfl, pow_add]
        exact completionIdentity 5 7 (lt_of_pow_lt_pow_left₀ 14 zero_le' (a.trans_lt hX)) b)) le_rfl
  have k2Impl := key ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))
    (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
    (k := ((u 0 + u 1) / u 3) ^ 7 * analyticAtIdentity D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
    (by rw [P]; unfold analyticAtIdentity; generalize subringIdentity D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
    (by simp only [map_mul, map_pow, powBoundInProof_69, hMapDivIdentity_8, one_pow, mul_one]
        exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
    (by rw [Z]
        refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [smallerPairValuationRatio, un 0, un 1, primrecGtUnpair, wittVector, max_self, min_self, map_div₀, map_mul, map_pow, map_pow, map_pow,
          map_div₀, map_div₀, wittVector, un 1, ← unfoldMapPowEq wittVector]
        have := leSupMemUnivLe_3 (D := D) w u 1 3
        refine pow_le_pow_left₀ zero_le' ?_ 7
        rw [div_eq_mul_inv, div_eq_mul_inv (_ * maxWronskianRatio D w u ^ 2)]
        exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
  have k3 := key (u 0 * subringIdentity D (u 0 / u 1) / u 3) (one (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
    (k := analyticAtIdentity D u 0 1 3 * analyticAtIdentity D u 0 1 3) (by rw [P]; unfold analyticAtIdentity; generalize subringIdentity D (u 0 / u 1) = x; field_simp)
    (by simp only [map_mul, map_pow, hMapDivIdentity_8, hMapDivIdentity_11, one_pow, mul_one])
    (by have a : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 ≤ dEqAdd D w δ u := Z ▸ le_max_of_le_left (le_max_left _ _)
        have b : pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
        rw [mul_pow] at a
        rw [map_mul, ← unfoldMapPowEq wittVector, mul_pow]
        exact lt_of_le_of_lt (by gcongr) (completionIdentity 6 6 N.1 a)))
  by_contra c
  have c1 := fun a b => c (k1Impl a b); have c2 := fun a b => c (k2Impl a le_rfl b); have c3Impl := fun a b => c (k3 a b le_rfl)
  generalize w (u 1 * nonnegativeMaxNonnegative D δ u) = x at c1 c2 c3Impl
  generalize w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3)) = y at c1 c2 c3Impl
  generalize w (u 0 * subringIdentity D (u 0 / u 1) / u 3) = z at c1 c2 c3Impl
  rcases le_total x y with a | a
  · exact (le_total z y).elim (c2 a) fun b => c3Impl (a.trans b) b
  · exact (le_total z x).elim (c1 a) fun b => c3Impl b (a.trans b)

theorem edgeLePrimrecSucc {u : Fin 4 → F} (s : SubMatrixRelEqCases D u) {B : Set F} (hB : algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (sub : ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u) (e : Σ x, (C.S x).Dir)
    {i j : Fin 4} (h : i ≠ j) : (∃ e', C.Edge e e') ∨
      min (primrecSucc ((C.S e.1).w e.2 (u i))) (primrecSucc ((C.S e.1).w e.2 (u j))) ≤ primrecSucc ((C.S e.1).w e.2 (u i + u j)) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (f | ⟨v, idealSpan, -, -, -, h3⟩)
  · simp [primrecSuccEqZero_2 f (hB (.inl ⟨i, rfl⟩)), primrecSuccEqZero_2 f (hB (.inr ⟨i, j, rfl⟩))]
  · have m := fun a ha => (h3 a (sub _ _ (mMemUnivImage (by norm_num) ha))).1
    rw [m _ (levelSevenMembership D _ u i), m _ (levelSevenMembership D _ u j), m _ (addMembership_21 _ u i j)]
    have o : ∀ k, v (u i + u j) ≤ v (u k) → primrecSucc (v (u k)) ≤ primrecSucc (v (u i + u j)) := fun k c =>
      (((multiplicativeIff (by simp [s.off i j h]) (by simp [s.ne])).1 c).resolve_left (by simp [idealSpan.1])).2
    exact min_le_iff.2 ((le_max_iff.1 (v.map_add _ _)).imp (o i) (o j))

end Arithmetic.LevelSeven
