import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace NumberFieldInjectiveCondition

lemma algebraMapLeOne_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma applyNonnegCastMulEq {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := algebraMapLeOne_3 w m
  have hn := algebraMapLeOne_3 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma finsuppMembershipIdentity {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (finsuppMembership t).map f = finsuppMembership (f t) := by
  simp [finsuppMembership, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma multEqOne (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma depIdentity_7 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (hvImpl : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have cardLeOfAddLeRight : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have hAlgebraMapEqAdd : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have htle : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra hNeInProof
  have htlt : O.valuation (t : L) < 1 := lt_of_le_of_ne htle hNeInProof
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) htlt
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hvImpl
  rw [hAlgebraMapEqAdd, h2] at h3
  exact lt_irrefl _ h3

lemma logPos_23 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma instConjActToConjAct {a ap K C0 B L psImpl : ℝ} (hap : ap = max a 0) (hValueNonneg_144 : 0 ≤ psImpl)
    (hps : psImpl ≤ K + 3 * L) (hbig : C0 + ap * K + B < 3 * (1 - ap) * L)
    (hlowImpl : 3 * L - C0 ≤ a * psImpl + B) : False := by
  have hValuationIdentity_23 : 0 ≤ ap := hap ▸ le_max_right _ _
  have e3Impl : a * psImpl ≤ ap * (K + 3 * L) :=
    calc a * psImpl ≤ ap * psImpl := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) hValueNonneg_144
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps hValuationIdentity_23
  nlinarith

end NumberFieldInjectiveCondition

theorem discrHeight : HeightBelowElimConditionCondition := by
  intro primeInProof_32 independentInProof_2 hSubMemIdeal hSubmoduleLeM hFLeM_2 hFPImpl a ha b B hF
  obtain ⟨R, hR0Impl, integerInProof_27⟩ := hSubmoduleLeM
  obtain ⟨c, t₀, hc0, hENNRealGt⟩ := hFLeM_2
  set ap := max a 0 with hap
  have hMaxLtIdentity : ap < 1 := max_lt ha one_pos
  have hValuationIdentity_23 : 0 ≤ ap := le_max_right _ _
  set K : ℝ := Real.log (small 2) + Real.log 6 with hK
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 with hC0Impl
  have hLogEqLogPos_7 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ j := ⟨_, rfl⟩
  have hjtImpl : j < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have hLeSelfPowIdentity_6 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have ht0Impl : t₀ ≤ t := by omega
  have hLogIdentity_19 : Real.log t = j * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have hbig : C0 + ap * K + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [hLogIdentity_19]
    have : (j₁ : ℝ) ≤ j := by rw [hj]; push_cast; linarith
    nlinarith
  have hmodImpl : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow j (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨⟨b', hMaxEqLeMaxRight, hb'⟩, habs, naturalInProof_70, carrierInProof_15⟩ := hFPImpl t a' hLeSelfPowIdentity_6 rfl
  have hHahnSeries_8 : (13 : ℤ) ≤ t := by exact_mod_cast hLeSelfPowIdentity_6
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have hM0Impl : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  set N : ℤ := 6 * ((t : ℤ) * M) with hN
  set n : ℤ := (small 2 : ℤ) * M with hn
  have hs0 : 0 < small 2 := Nat.factorial_pos _
  have inlInr : N ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by omega) hM0Impl.ne')
  have hn0Impl : n ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') hM0Impl.ne'
  have hFinsuppMembershipEqBy : AlgebraicNumbersFixedClassesPadic (1 + 1) (finsuppMembership (t : ℤ)) N := by
    intro κ _ hMulEqLeCeil
    rw [NumberFieldInjectiveCondition.finsuppMembershipIdentity]
    simp only [hN, hM, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_natCast] at hMulEqLeCeil
    obtain ⟨h6Impl, hp⟩ := mul_ne_zero_iff.1 hMulEqLeCeil
    simp only [eq_intCast, Int.cast_natCast]
    exact (hSubMemIdeal κ (t : κ) h6Impl).1 (by rw [show (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) =
      (t : κ) * ((t + 1) * (3 * t -          1) * (t - 3)) by ring]; exact hp)
  obtain ⟨S, hS, hS0, hSLeMul⟩ := primeInProof_32 ℚ n hn0Impl
  have hp : ∀ v : InfinitePlace ℚ, (C ((t : ℚ) / c) * (X - 1)).natDegree ≤ 1 ∧
      (C ((t : ℚ) / c) * (X - 1)).eval a' ≠ 0 ∧ ∀ σ : ℚ →+* ℂ, InfinitePlace.mk σ = v →
        4 * eNNRealLeMetric ((C ((t : ℚ) / c) * (X - 1)).map σ) ((finsuppMembership (t : ℤ)).map (Int.castRingHom ℂ))
          ≤ 1 := by
    intro v
    refine ⟨by compute_degree!, ?_, fun σ _ => ?_⟩
    · simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
      refine mul_ne_zero (div_ne_zero (by positivity) (by exact_mod_cast hc0)) fun h => ?_
      rw [h, abs_zero] at naturalInProof_70
      norm_num at naturalInProof_70
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, NumberFieldInjectiveCondition.finsuppMembershipIdentity]
      simp only [map_div₀, map_natCast]
      exact hENNRealGt t ht0Impl
  have differentiableOnEqExp : ∀ (L : Type) [Field L] [Algebra ℚ L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), y ≠ 0 → y ^ 2 = aeval x (finsuppMembership (t : ℤ)) →
        ValuationSubringAlgebraMapCondition_2 O D x y (R * x ^ 1 / y * D x) ∧
          (O.valuation (algebraMap ℚ L a') < 1 → ValuationSubringAlgebraMapCondition_2 O D x y (R / y * D x)) := by
    intro L _ _ D O x y hy hxy
    have h := integerInProof_27 (t : ℤ) L D O x y hmodImpl hy hxy
    exact ⟨by simpa only [pow_one] using h.1, fun hvImpl => h.2 (NumberFieldInjectiveCondition.depIdentity_7 O t hLeSelfPowIdentity_6 a' rfl hvImpl)⟩
  obtain ⟨A, hA, hgood, hlowImpl⟩ := independentInProof_2 ℚ 1 R (finsuppMembership (t : ℤ)) N a' b'
    (fun _ => C ((t : ℚ) / c) * (X - 1)) inlInr hR0Impl hFinsuppMembershipEqBy hMaxEqLeMaxRight hb' hp differentiableOnEqExp
  have hS' : ∀ w ∉ S, GoodReduction 2 A w.1 := by
    intro w hw
    obtain ⟨hsmImpl, hWMemM⟩ := NumberFieldInjectiveCondition.applyNonnegCastMulEq w (small 2) M (hS w hw)
    have hsmImpl_2 := hsmImpl
    have hdivImpl : 78 ∣ small 2 := by
      unfold small; exact Nat.dvd_factorial (by norm_num) (by norm_num)
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small 2 : ℤ) := by exact_mod_cast hdivImpl
    rw [hq] at hsmImpl
    have hDivPosIdentity_4 := (NumberFieldInjectiveCondition.applyNonnegCastMulEq w 78 q hsmImpl).1
    have hGcdConditionIdentity := NumberFieldInjectiveCondition.applyNonnegCastMulEq w 6 13 (by norm_num at hDivPosIdentity_4 ⊢; exact hDivPosIdentity_4)
    have ht1Impl : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := hGcdConditionIdentity.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have hN1 : w ((N : ℤ) : ℚ) = 1 := by
      show w (((6 * ((t : ℤ) * M)) : ℤ) : ℚ) = 1
      rw [Int.cast_mul, Int.cast_mul, map_mul, map_mul, hGcdConditionIdentity.1, ht1Impl, hWMemM]; norm_num
    rw [Int.cast_natCast] at hsmImpl_2
    exact hgood w hN1 hsmImpl_2
  have hRootInProof_4 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) A S hA hS' 1 one_pos
  have hb := hlowImpl _ hRootInProof_4
  simp only [Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr, Int.cast_one,
    abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique, NumberFieldInjectiveCondition.multEqOne,
    Rat.infinitePlace_apply, eval_mul, eval_C, eval_sub, eval_X, eval_one] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have normAddLe : (13 : ℝ) ≤ t := by exact_mod_cast hLeSelfPowIdentity_6
  have hMulEqMulNonneg_27 : (0 : ℝ) < t := by linarith only [normAddLe]
  have hplImpl : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c) ≤
      Real.log ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
    have h8Impl : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 naturalInProof_70
    have hx : (t : ℝ) / (8 * c) ≤ ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|(t : ℚ) / c * (a' - 1)| : ℚ) = t / c * |a' - 1| by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < t / c)]]
      push_cast at h8Impl ⊢
      calc (t : ℝ) / (8 * c) = t / c * (1 / 8) := by field_simp
        _ ≤ t / c * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div hMulEqMulNonneg_27.ne' (by positivity), Real.log_mul (by norm_num) hc.ne'] at this
  have hSMemR : (0 : ℝ) < small 2 := by exact_mod_cast hs0
  have hnR : ((n : ℤ) : ℝ) = (small 2 : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3)) := by
    show ((((small 2 : ℕ) : ℤ) * (((t : ℤ) + 1) * (3 * t - 1) * (t - 3)) : ℤ) : ℝ) = _
    push_cast; ring
  obtain ⟨hGcdConditionLogPos, hMulEqMulLeOfLeOneRight⟩ := NumberFieldInjectiveCondition.logPos_23 normAddLe
  have hps : primeSum (S : Set (FinitePlace ℚ)) ≤ K + 3 * Real.log t := by
    have h := hSLeMul
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnR, abs_of_pos (mul_pos hSMemR hGcdConditionLogPos),
      Real.log_mul hSMemR.ne' hGcdConditionLogPos.ne'] at h
    rw [hK]; linarith only [h, hMulEqMulLeOfLeOneRight]
  rw [hplImpl, sub_zero] at hb
  exact NumberFieldInjectiveCondition.instConjActToConjAct hap hS0 hps hbig
    (by linarith only [hb, carrierInProof_15, hlg, hC0Impl])

end Arithmetic.MilnorWood.SharpnessExamples
