import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace PerfectFieldCondition

variable {k : Type} [Field k]

theorem orderEqM {s : k⸨X⸩} {m : ℤ} (hm : s.coeff m ≠ 0) (hlt : ∀ n < m, s.coeff n = 0) :
    s.order = m := by
  have hs : s ≠ 0 := by rintro rfl; simp at hm
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  rw [not_le] at h
  exact hs (HahnSeries.coeff_order_eq_zero.1 (hlt _ h))

theorem sEqOrder {s : k⸨X⸩} (hs : ∀ n ≤ 0, s.coeff n = 0) : s = 0 ∨ 1 ≤ s.order := by
  by_cases h : s = 0
  · exact Or.inl h
  · right
    by_contra h'
    rw [not_le] at h'
    exact h (HahnSeries.coeff_order_eq_zero.1 (hs _ (by omega)))

theorem aevalEqCoeff_17 (q : k[X]) (n : ℤ) :
    (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff n =
      if n ≤ 0 then q.coeff (-n).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i r =>
    rw [aeval_monomial, HahnSeries.single_pow, LaurentSeries.algebraMap_apply,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single, coeff_monomial]
    simp only [smul_neg, nsmul_eq_mul, mul_one, one_pow, smul_eq_mul]
    by_cases h1 : n = -(i : ℤ)
    · subst h1
      simp
    · simp only [h1, ↓reduceIte, mul_zero]
      by_cases h2 : n ≤ 0
      · have h3 : i ≠ (-n).toNat := by omega
        simp [h2, h3]
      · simp [h2]

theorem aevalDistinct_31 {q : k[X]} (hq : q ≠ 0) :
    aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q ≠ 0 ∧
      (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).order = -(q.natDegree : ℤ) := by
  have hc : (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff (-(q.natDegree : ℤ)) ≠ 0 := by
    have h0 : -(q.natDegree : ℤ) ≤ 0 := by omega
    simp only [aevalEqCoeff_17, h0, ↓reduceIte]
    simpa using hq
  refine ⟨fun h => by rw [h] at hc; simp at hc, orderEqM hc fun n hn => ?_⟩
  rw [aevalEqCoeff_17]
  split_ifs with h
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

theorem tendstoIdentity_3 (s : k⸨X⸩) (M : ℕ) (hs : ∀ n < -(M : ℤ), s.coeff n = 0) :
    ∃ P : k[X], ∀ n ≤ 0, (s - aeval (HahnSeries.single (-1 : ℤ) (1 : k)) P).coeff n = 0 := by
  refine ⟨∑ i ∈ Finset.range (M + 1), monomial i (s.coeff (-(i : ℤ))), fun n hn => ?_⟩
  rw [HahnSeries.coeff_sub, aevalEqCoeff_17, finsetSum_coeff]
  simp only [hn, ↓reduceIte, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have : -(((-n).toNat : ℕ) : ℤ) = n := by omega
    rw [this, sub_self]
  · rw [Finset.mem_range] at h
    rw [hs n (by omega), sub_zero]

theorem orderIdentity_21 {a b : k⸨X⸩} (ha : ∀ n < 0, a.coeff n = 0) (hb : b ≠ 0) (hbo : b.order < 0) :
    (a + b).order = b.order := by
  refine orderEqM ?_ fun n hn => ?_
  · rw [HahnSeries.coeff_add, ha _ hbo, zero_add]
    exact mt HahnSeries.coeff_order_eq_zero.1 hb
  · rw [HahnSeries.coeff_add, ha _ (by omega), HahnSeries.coeff_eq_zero_of_lt_order hn, add_zero]

def valueNonneg_3 : Subring k⸨X⸩ where
  carrier := {s | 0 ≤ s.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  mul_mem' := by
    intro a b ha hb
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    show 0 ≤ (a * b).order
    rw [HahnSeries.order_mul h1 h2]
    exact add_nonneg ha hb
  neg_mem' := by
    intro a ha
    show 0 ≤ (-a).order
    rw [HahnSeries.order_neg]
    exact ha

def valuationSubringInProof_29 {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  toSubring := (valueNonneg_3 (k := k)).comap j.toRingHom
  mem_or_inv_mem' := by
    intro f
    by_cases h : 0 ≤ (j f).order
    · exact Or.inl h
    · right
      rw [not_le] at h
      have hf : j f ≠ 0 := by
        intro h0
        rw [h0, HahnSeries.order_zero] at h
        exact lt_irrefl _ h
      show 0 ≤ (j.toRingHom f⁻¹).order
      change 0 ≤ (j f⁻¹).order
      rw [map_inv₀]
      have := HahnSeries.order_mul hf (inv_ne_zero hf)
      rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at this
      omega

theorem valuationSubringIffOrder_2 {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    f ∈ valuationSubringInProof_29 j ↔ 0 ≤ (j f).order := Iff.rfl

end PerfectFieldCondition

theorem ptsRev : EvalConditionSubalgebraCondition_2 := by
  intro E inlEqMvPolynomial pts rev k K _ _ _ _ g G x y hG hH
  classical
  obtain ⟨h2, hsep, hdegImpl, c, hc⟩ := id hG
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    simp at hdegImpl
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, leadingCoeff_eq_zero] at hc
    exact hG0Impl hc
  have hDPos : 0 < G.natDegree := by omega
  obtain ⟨hRev_7, hFinrankIdentity_12, computableInProof_142⟩ := rev k K g G hG
  have hHImpl := computableInProof_142 x y hH
  have logHeightLeFinrank : (reflect (2 * g + 2) G).eval 0 = c * c := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by omega), Nat.sub_zero, ← hdegImpl, ← hc]
    rfl
  obtain ⟨jp, hHahnSeries_38, hHahnSeries_44, hHahnSeries_53, -⟩ :=
    pts k K _ _ _ h2 hRev_7 hFinrankIdentity_12 hHImpl 0 c hc0 (by rw [logHeightLeFinrank]; ring)
  obtain ⟨matrixMvPolynomial, hAddIdentity_54, hHahnSeries_41, hHahnSeries_55, -⟩ :=
    pts k K _ _ _ h2 hRev_7 hFinrankIdentity_12 hHImpl 0 (-c) (neg_ne_zero.mpr hc0) (by rw [logHeightLeFinrank]; ring)
  set T : k⸨X⸩ := HahnSeries.single (-1 : ℤ) 1 with hT
  have hx0 : x ≠ 0 := fun h => hH.1 (h ▸ isAlgebraic_zero)
  have powLePowIffRightOfLtOne : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) * T = 1 := by
    rw [hT, HahnSeries.single_mul_single]
    simp
  have jx : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 → j x = T := by
    intro j hj
    rw [map_zero, zero_add] at hj
    have h1 : j x * j x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    rw [hj] at h1
    calc j x = j x * (HahnSeries.single 1 1 * T) := by rw [powLePowIffRightOfLtOne, mul_one]
      _ = T := by rw [← mul_assoc, h1, one_mul]
  have hHahnSeries_27 := jx jp hHahnSeries_38
  have hHahnSeries_30 := jx matrixMvPolynomial hAddIdentity_54
  have hAevalIdentity_192 : ∀ j : K →ₐ[k] k⸨X⸩, j x = T → ∀ p : k[X], j (aeval x p) = aeval T p := by
    intro j h p
    rw [← Polynomial.aeval_algHom_apply, h]
  set y' := y / x ^ (g + 1) with hy'
  have hyyImpl : y = x ^ (g + 1) * y' := by
    rw [hy']
    field_simp
  have hsq : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 →
      j y' ^ 2 = aeval (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) (reflect (2 * g + 2) G) := by
    intro j hj
    rw [← map_pow, hHImpl.2.1, ← Polynomial.aeval_algHom_apply, hj, map_zero, zero_add]
  have hpmImpl : jp y' = -matrixMvPolynomial y' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq jp hHahnSeries_38).trans (hsq matrixMvPolynomial hAddIdentity_54).symm) with h | h
    · exfalso
      have h' := congrArg (fun s : k⸨X⸩ => s.coeff 0) h
      simp only [hHahnSeries_53, hHahnSeries_55] at h'
      have h2InProof_4 : (2 : k) * c = 0 := by linear_combination h'
      rcases mul_eq_zero.mp h2InProof_4 with h3 | h3
      · exact h2 h3
      · exact hc0 h3
    · exact h
  have hMapMulIdentity_10 : matrixMvPolynomial y = T ^ (g + 1) * matrixMvPolynomial y' := by rw [hyyImpl, map_mul, map_pow, hHahnSeries_30]
  have evalGt_24 : jp y = -matrixMvPolynomial y := by rw [hMapMulIdentity_10, hyyImpl, map_mul, map_pow, hHahnSeries_27, hpmImpl, mul_neg]
  have hHahnSeries_28 : matrixMvPolynomial y' ≠ 0 := by
    intro h
    rw [h] at hHahnSeries_55
    simp only [HahnSeries.coeff_zero] at hHahnSeries_55
    exact hc0 (neg_eq_zero.mp hHahnSeries_55.symm)
  have hT0Impl : T ≠ 0 := by simp [hT]
  have isOpenInProof_32 : T.order = -1 := HahnSeries.order_single one_ne_zero
  have algebraMapInProof_146 : matrixMvPolynomial y ≠ 0 := by
    rw [hMapMulIdentity_10]
    exact mul_ne_zero (pow_ne_zero _ hT0Impl) hHahnSeries_28
  have hOrderEqAdd : (matrixMvPolynomial y).order = -((g : ℤ) + 1) := by
    rw [hMapMulIdentity_10, HahnSeries.order_mul (pow_ne_zero _ hT0Impl) hHahnSeries_28, HahnSeries.order_pow, isOpenInProof_32, hHahnSeries_41]
    simp
  have hInjectiveEqToRingHom_6 : Function.Injective matrixMvPolynomial := matrixMvPolynomial.toRingHom.injective
  have hInjectiveEqToRingHom_4 : Function.Injective jp := jp.toRingHom.injective
  obtain ⟨-, -, hrep⟩ := inlEqMvPolynomial k K G x y h2 hsep hDPos hH
  let S := Algebra.adjoin k {x}
  let IC := integralClosure S K
  let V := PerfectFieldCondition.valuationSubringInProof_29 matrixMvPolynomial
  let mvPolynomialEval_8 : Subalgebra k K :=
    { toSubsemiring := V.toSubring.toSubsemiring
      algebraMap_mem' := fun a => by
        show 0 ≤ (matrixMvPolynomial (algebraMap k K a)).order
        rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] }
  let R : Subalgebra k K := IC.restrictScalars k ⊓ mvPolynomialEval_8
  have placeCondition_2 : ∀ f, f ∈ R ↔ IsIntegral S f ∧ 0 ≤ (matrixMvPolynomial f).order := fun f => Iff.rfl
  have hAevalIdentity_151 : ∀ p q : k[X], matrixMvPolynomial (aeval x p + aeval x q * y) = aeval T p + aeval T q * matrixMvPolynomial y := by
    intro p q
    rw [map_add, map_mul, hAevalIdentity_192 matrixMvPolynomial hHahnSeries_30, hAevalIdentity_192 matrixMvPolynomial hHahnSeries_30]
  have hAevalIdentity_146 : ∀ p q : k[X], jp (aeval x p + aeval x q * y) =
      matrixMvPolynomial (aeval x p + aeval x q * y) + HahnSeries.C (-2 : k) * (aeval T q * matrixMvPolynomial y) := by
    intro p q
    rw [hAevalIdentity_151, map_add, map_mul, hAevalIdentity_192 jp hHahnSeries_27, hAevalIdentity_192 jp hHahnSeries_27, evalGt_24]
    simp only [map_neg, map_ofNat]
    ring
  have hC : (HahnSeries.C (-2 : k) : k⸨X⸩) ≠ 0 := by
    intro h
    rw [map_eq_zero_iff _ HahnSeries.C_injective, neg_eq_zero] at h
    exact h2 h
  have hAevalNonneg : ∀ p q : k[X], q ≠ 0 → 0 ≤ (matrixMvPolynomial (aeval x p + aeval x q * y)).order →
      (jp (aeval x p + aeval x q * y)).order = -((q.natDegree : ℤ) + g + 1) := by
    intro p q hq hV
    obtain ⟨hAevalGtElim, hQ⟩ := PerfectFieldCondition.aevalDistinct_31 hq
    have hB0 : HahnSeries.C (-2 : k) * (aeval T q * matrixMvPolynomial y) ≠ 0 :=
      mul_ne_zero hC (mul_ne_zero hAevalGtElim algebraMapInProof_146)
    have isOpenInProof_33 : (HahnSeries.C (-2 : k) * (aeval T q * matrixMvPolynomial y)).order =
        -((q.natDegree : ℤ) + g + 1) := by
      rw [HahnSeries.order_mul hC (mul_ne_zero hAevalGtElim algebraMapInProof_146), HahnSeries.order_mul hAevalGtElim algebraMapInProof_146,
        HahnSeries.order_C, hQ, hOrderEqAdd]
      ring
    rw [hAevalIdentity_146, PerfectFieldCondition.orderIdentity_21 (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order
      (by omega)) hB0 (by rw [isOpenInProof_33]; omega), isOpenInProof_33]
  have hdich : ∀ f ∈ R, (jp f).order = 0 ∨ (jp f).order ≤ -((g : ℤ) + 1) := by
    intro f hf
    obtain ⟨hI, hV⟩ := (placeCondition_2 f).1 hf
    obtain ⟨p, q, rfl⟩ := ((hrep f).2).1 hI
    by_cases hq : q = 0
    · left
      subst hq
      rw [hAevalIdentity_146, hAevalIdentity_151] at *
      simp only [map_zero, zero_mul, mul_zero, add_zero] at hV ⊢
      refine le_antisymm ?_ hV
      by_cases hp : p = 0
      · simp [hp]
      · rw [(PerfectFieldCondition.aevalDistinct_31 hp).2]
        omega
    · right
      rw [hAevalNonneg p q hq hV]
      omega
  have hu : ∀ i : ℕ, ∃ u ∈ R, (jp u).order = -((i : ℤ) + g + 1) ∧ u ≠ 0 ∧
      ∀ n ≤ 0, (matrixMvPolynomial u).coeff n = 0 := by
    intro i
    have singleInProof_50 : (X ^ i : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    obtain ⟨hAevalGtElim, hQ⟩ := PerfectFieldCondition.aevalDistinct_31 singleInProof_50
    have hs : ∀ n < -((i + g + 1 : ℕ) : ℤ), (aeval T (X ^ i : k[X]) * matrixMvPolynomial y).coeff n = 0 := by
      intro n hn
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hAevalGtElim algebraMapInProof_146, hQ, natDegree_X_pow, hOrderEqAdd]
      push_cast at hn
      omega
    obtain ⟨P, hP⟩ := PerfectFieldCondition.tendstoIdentity_3 _ _ hs
    have hAevalIdentity_161 : matrixMvPolynomial (aeval x (-P) + aeval x (X ^ i : k[X]) * y) =
        aeval T (X ^ i : k[X]) * matrixMvPolynomial y - aeval T P := by
      rw [hAevalIdentity_151, map_neg]
      ring
    have hcoefImpl : ∀ n ≤ 0, (matrixMvPolynomial (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).coeff n = 0 := by
      rw [hAevalIdentity_161]
      exact hP
    have hV : 0 ≤ (matrixMvPolynomial (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).order := by
      rcases PerfectFieldCondition.sEqOrder hcoefImpl with h | h
      · rw [h, HahnSeries.order_zero]
      · omega
    have ho := hAevalNonneg (-P) (X ^ i) singleInProof_50 hV
    rw [natDegree_X_pow] at ho
    refine ⟨_, (placeCondition_2 _).2 ⟨(hrep _).2.2 ⟨-P, X ^ i, rfl⟩, hV⟩, ho, ?_, hcoefImpl⟩
    intro h0
    rw [h0, map_zero, HahnSeries.order_zero] at ho
    omega
  obtain ⟨u, hSpecEqFromSpec, -, hu0, hHahnSeries_51⟩ := hu 0
  have hZeroMulDistinct_2 : matrixMvPolynomial u ≠ 0 := fun h => hu0 (hInjectiveEqToRingHom_6 (h.trans (map_zero matrixMvPolynomial).symm))
  have hu1 : 1 ≤ (matrixMvPolynomial u).order := (PerfectFieldCondition.sEqOrder hHahnSeries_51).resolve_left hZeroMulDistinct_2
  have hpushImpl : ∀ z : K, IsIntegral S z → ∃ N : ℕ, u ^ N * z ∈ R := by
    intro z hz
    refine ⟨(-(matrixMvPolynomial z).order).toNat, (placeCondition_2 _).2 ⟨(((placeCondition_2 u).1 hSpecEqFromSpec).1.pow _).mul hz, ?_⟩⟩
    by_cases hz0Impl : z = 0
    · simp [hz0Impl]
    have iooCarrier_5 : matrixMvPolynomial z ≠ 0 := fun h => hz0Impl (hInjectiveEqToRingHom_6 (h.trans (map_zero matrixMvPolynomial).symm))
    rw [map_mul, map_pow, HahnSeries.order_mul (pow_ne_zero _ hZeroMulDistinct_2) iooCarrier_5, HahnSeries.order_pow,
      nsmul_eq_mul]
    have hN := Int.self_le_toNat (-(matrixMvPolynomial z).order)
    nlinarith
  have hValuationIdentity : ∀ f : K, ∃ c ∈ R, c ≠ 0 ∧ c * f ∈ R := by
    intro f
    obtain ⟨p, q, s, hs0, hfsImpl⟩ := (hrep f).1
    have hsIImpl : IsIntegral S (aeval x s) := (hrep _).2.2 ⟨s, 0, by simp⟩
    have hfI : IsIntegral S (f * aeval x s) := (hrep _).2.2 ⟨p, q, hfsImpl⟩
    obtain ⟨submoduleMatrix, h1⟩ := hpushImpl _ hsIImpl
    obtain ⟨N2, h2'⟩ := hpushImpl _ hfI
    have hs0Impl : aeval x s ≠ 0 := fun h => hH.1 ⟨s, hs0, h⟩
    refine ⟨u ^ (submoduleMatrix + N2) * aeval x s, ?_, ?_, ?_⟩
    · have : u ^ (submoduleMatrix + N2) * aeval x s = u ^ N2 * (u ^ submoduleMatrix * aeval x s) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem hSpecEqFromSpec _) h1
    · exact mul_ne_zero (pow_ne_zero _ hu0) hs0Impl
    · have : u ^ (submoduleMatrix + N2) * aeval x s * f = u ^ submoduleMatrix * (u ^ N2 * (f * aeval x s)) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem hSpecEqFromSpec _) h2'
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨c, hc, hc0, hcz⟩ := hValuationIdentity z
    refine ⟨⟨c * z, hcz⟩, ⟨c, hc⟩, ?_⟩
    change z = c * z / c
    field_simp
  have hIsIntegrallyClosedEqBy : IsIntegrallyClosed R := by
    rw [isIntegrallyClosed_iff K]
    intro z hz
    have hzV : IsIntegral V z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom V
        fun r => ((placeCondition_2 r.1).1 r.2).2) (RingHom.id K) (by ext; rfl) hz
    have hzI : IsIntegral IC z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom IC
        fun r => ((placeCondition_2 r.1).1 r.2).1) (RingHom.id K) (by ext; rfl) hz
    have hCoeffMemS : IsIntegral S z := isIntegral_trans (A := IC) z hzI
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).1 (inferInstance : IsIntegrallyClosed V) hzV
    have hOrderEqBy_3 : 0 ≤ (matrixMvPolynomial z).order := by
      rw [← hw]
      exact w.2
    exact ⟨⟨z, (placeCondition_2 z).2 ⟨hCoeffMemS, hOrderEqBy_3⟩⟩, rfl⟩
  let A : Subalgebra k k⸨X⸩ := R.map jp
  have hA : ∀ f ∈ A, f.order = 0 ∨ f.order ≤ -((g : ℤ) + 1) := by
    rintro f ⟨r, hr, rfl⟩
    exact hdich r hr
  refine (E.degreeLeGenus k K g jp A ⟨fun f hf => ?_, ?_⟩
    (IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R jp hInjectiveEqToRingHom_4).toRingEquiv)
    ⟨?_, fun f => ?_⟩).1
  · rcases hA f hf with h | h <;> omega
  · have hsetImpl : {n : ℕ | ∀ f ∈ A, f.order ≠ -n} = (Finset.Icc 1 g : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · intro h
        constructor
        · by_contra h0
          have hn : n = 0 := by omega
          apply h 1 A.one_mem
          simp [hn]
        · by_contra hn
          obtain ⟨v, aevalPderiv_4, hvo, -⟩ := hu (n - (g + 1))
          apply h (jp v) ⟨v, aevalPderiv_4, rfl⟩
          rw [hvo]
          omega
      · rintro ⟨h1, h2⟩ f hf
        rcases hA f hf with h | h <;> omega
    rw [hsetImpl, Set.encard_coe_eq_coe_finsetCard]
    simp
  · rintro _ ⟨r, -, rfl⟩
    exact ⟨r, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := hValuationIdentity f
    refine ⟨jp c, ⟨c, hc, rfl⟩, fun h => hc0 (hInjectiveEqToRingHom_4 (h.trans (map_zero jp).symm)), ?_⟩
    rw [← map_mul]
    exact ⟨c * f, hcf, rfl⟩

end Arithmetic.MilnorWood.SharpnessExamples
