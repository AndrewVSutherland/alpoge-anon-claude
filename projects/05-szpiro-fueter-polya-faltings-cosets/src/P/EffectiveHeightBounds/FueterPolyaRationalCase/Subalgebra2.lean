module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace FrameEndConditionCondition

section hbcInProof_2
variable {K L : Type} [Field K] [Field L]

theorem valuationIffMaximalIdeal (O : ValuationSubring K) (z : K) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [← ValuationSubring.valuation_le_one_iff, not_le,
      Valuation.one_lt_val_iff _ (inv_ne_zero hz),
      inv_inv]
    simp [hz]

theorem valuationIff_28 (O : ValuationSubring K) (z : K) :
    O.valuation z = 1 ↔ z ∈ O ∧ ¬ O.valuation z < 1 := by
  rw [← ValuationSubring.valuation_le_one_iff, not_lt, le_antisymm_iff]

variable {O : ValuationSubring K} {O' : ValuationSubring L} {g : K →+* L}

theorem comapIffValuation_13 (h : O'.comap g = O) (z : K) : O'.valuation (g z) < 1 ↔ O.valuation z < 1 := by
  rw [valuationIffMaximalIdeal, valuationIffMaximalIdeal, ← h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuationIff_49 (h : O'.comap g = O) (z : K) : O'.valuation (g z) = 1 ↔ O.valuation z = 1 := by
  rw [valuationIff_28, valuationIff_28, comapIffValuation_13 h, ← h, ValuationSubring.mem_comap]

theorem comapNeTop (h : O'.comap g = O) (hO : O ≠ ⊤) : O' ≠ ⊤ := by
  rintro rfl
  apply hO
  rw [← h]
  ext z
  simp

theorem valuationLtOne_60 {x y : K} (hx : O.valuation x < 1) (hy : O.valuation y < 1) :
    O.valuation (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem valuationLtOne_22 {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).mpr hx)) hy

theorem oMembership_5 (p : K[X]) (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ O) {z : K}
    (hz : p.eval z = 0) :
    z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have hi : IsIntegral O z := ⟨q, hm, by rw [← eval_map, hq, hz]⟩
  obtain ⟨r, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).mp hi
  exact r.2

end hbcInProof_2

section FieldOfModuli
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {O : ValuationSubring K}

theorem bMemO_3 {z : K} (hz : LeadInlCarrier O z) : z ∈ O := by
  have := hz X X_ne_zero
  rw [aeval_X] at this
  rw [← ValuationSubring.valuation_le_one_iff]
  exact this.le

theorem oMembership_66 {z : K} (hz : LeadInlCarrier O z) (q : ℚ) : (q : K) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have := hz (C q) (C_ne_zero.mpr hq)
    rw [aeval_C, eq_ratCast] at this
    rw [← ValuationSubring.valuation_le_one_iff]
    exact this.le

theorem aevalAevalAlgHomApply {O' : ValuationSubring L} {g : K →+* L} (h : O'.comap g = O) {x : K}
    (hx : LeadInlCarrier O' (g x)) : LeadInlCarrier O x := fun p hp => by
  have := hx p hp
  rwa [show aeval (g x) p = g (aeval x p) from aeval_algHom_apply g.toRatAlgHom x p,
    valuationIff_49 h] at this

def subalgebraInProof_231 (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => (eq_ratCast (algebraMap ℚ K) q).symm ▸ hq q }

theorem aevalAevalIdentity_45 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (G : BinaryPolynomialImpl) : aevalAeval (φ x) (φ y) G = φ (aevalAeval x y G) := by
  have : (aevalAeval (φ x) (φ y) : BinaryPolynomialImpl →ₐ[ℚ] B) = φ.comp (aevalAeval x y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this G)

theorem aevalMemAdjoin (hq : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : x ∈ O) (p : ℚ[X]) : aeval x p ∈ O := by
  have h : aeval x p = (subalgebraInProof_231 O hq).val (aeval (⟨x, hx⟩ : subalgebraInProof_231 O hq) p) :=
    aeval_algHom_apply (subalgebraInProof_231 O hq).val (⟨x, hx⟩ : subalgebraInProof_231 O hq) p
  rw [h]
  exact (aeval (⟨x, hx⟩ : subalgebraInProof_231 O hq) p).2

theorem subalgebraMembership_6 (P : ComputableIrreducibleCondition K) (hq : ∀ q : ℚ, (q : K) ∈ O) (hx : P.x ∈ O) (hy : P.y ∈ O) (G : BinaryPolynomialImpl) :
    P.instMulIdentityCard G ∈ O := by
  have h : P.instMulIdentityCard G =
      (subalgebraInProof_231 O hq).val (aevalAeval (⟨P.x, hx⟩ : subalgebraInProof_231 O hq) ⟨P.y, hy⟩ G) :=
    aevalAevalIdentity_45 (subalgebraInProof_231 O hq).val ⟨P.x, hx⟩ ⟨P.y, hy⟩ G
  rw [h]
  exact (aevalAeval (⟨P.x, hx⟩ : subalgebraInProof_231 O hq) ⟨P.y, hy⟩ G).2

theorem hahnSeriesCoeffSumEq {P : ComputableIrreducibleCondition K} {P' : ComputableIrreducibleCondition L} (g : K →+* L) (hx : P'.x = g P.x) (hy : P'.y = g P.y)
    (G : BinaryPolynomialImpl) : P'.instMulIdentityCard G = g (P.instMulIdentityCard G) := by
  rw [ComputableIrreducibleCondition.instMulIdentityCard, ComputableIrreducibleCondition.instMulIdentityCard, hx, hy]
  exact aevalAevalIdentity_45 g.toRatAlgHom P.x P.y G

theorem aevalAevalEqAeval_6 (x y : K) (n : ℕ) (p : ℚ[X]) :
    aevalAeval x y (monomial n p : BinaryPolynomialImpl) = aeval x p * y ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

theorem subIdentity_202 (P : ComputableIrreducibleCondition K) (f : BinaryPolynomialImpl) (q : ℚ) : P.instMulIdentityCard (f - C (C q)) = P.instMulIdentityCard f - q := by
  rw [ComputableIrreducibleCondition.instMulIdentityCard, ComputableIrreducibleCondition.instMulIdentityCard, map_sub, aevalAeval_C, aeval_C, eq_ratCast]

theorem aevalIdentity_616 (P : ComputableIrreducibleCondition K) (f : BinaryPolynomialImpl) : P.instMulIdentityCard f = (f.map (aeval P.x).toRingHom).eval P.y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [ComputableIrreducibleCondition.instMulIdentityCard] at *; rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n p =>
    rw [ComputableIrreducibleCondition.instMulIdentityCard, aevalAevalEqAeval_6, Polynomial.map_monomial, eval_monomial]
    rfl

theorem valueEqZero_1478 (D : Derivation ℚ K K) (q : ℚ) : D (q : K) = 0 := by
  rw [← eq_ratCast (algebraMap ℚ K) q]
  exact D.map_algebraMap q

theorem derivativeIdentity_63 (P : ComputableIrreducibleCondition K) (G : BinaryPolynomialImpl) : P.D₂ (P.instMulIdentityCard G) = P.instMulIdentityCard (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [ComputableIrreducibleCondition.instMulIdentityCard] at *
    rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n p =>
    rw [ComputableIrreducibleCondition.instMulIdentityCard, ComputableIrreducibleCondition.instMulIdentityCard, derivative_monomial, aevalAevalEqAeval_6, aevalAevalEqAeval_6,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, P.dual.2.2.1, P.dual.2.2.2]
    simp only [map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, mul_one]
    ring

theorem monicEqNatDegree_10 {f : BinaryPolynomialImpl} (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℚ) : (f - C (C c)).Monic :=
  hf.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))

end FieldOfModuli

section MvPolynomialPolynomialConstBallData
variable {K : Type} [Field K] [CharZero K]

theorem aevalEqAlgebraMap (hS : SubmoduleColIdentityCondition) (P : ComputableIrreducibleCondition K) (O : ValuationSubring K) (f : BinaryPolynomialImpl) (a b : ℚ) (s : K)
    (hf : f.Monic) (hd : 0 < f.natDegree) (hab : a ≠ b) (hsmImpl : SmoothImpl (f - C (C a)))
    (hx : LeadInlCarrier O P.x) (hG : O.valuation (P.instMulIdentityCard f - a) < 1) (h0 : P.instMulIdentityCard f - a ≠ 0)
    (hs : s ^ 3 * (P.instMulIdentityCard f - b) = P.instMulIdentityCard f - a) :
    P.y ∈ O ∧ s ∈ O ∧ P.instMulIdentityCard (derivative f) ≠ 0 ∧ (P.instMulIdentityCard (derivative f))⁻¹ ∈ O ∧ s ≠ 0 ∧
      P.arithmeticEqMvPolynomial P.x s = P.instMulIdentityCard (derivative f) * (a - b) / (3 * s ^ 2 * (P.instMulIdentityCard f - b) ^ 2) := by
  have hq := oMembership_66 hx
  have hxO := bMemO_3 hx
  have setInProof_4 : P.instMulIdentityCard f - a ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff]
    exact hG.le
  have hFMemO : P.instMulIdentityCard f ∈ O := by simpa using add_mem setInProof_4 (hq a)
  have hyO : P.y ∈ O := by
    refine oMembership_5 (f.map (aeval P.x).toRingHom - C (P.instMulIdentityCard f)) ?_ (fun n => ?_) ?_
    · exact (hf.map _).sub_of_left (degree_C_le.trans_lt
        (by rw [hf.degree_map]; exact natDegree_pos_iff_degree_pos.mp hd))
    · rw [coeff_sub, coeff_map, coeff_C]
      split_ifs
      · exact sub_mem (aevalMemAdjoin hq hxO _) hFMemO
      · rw [sub_zero]
        exact aevalMemAdjoin hq hxO _
    · rw [eval_sub, eval_C, ← aevalIdentity_616, sub_self]
  have hAlgebraMapIffValuation : O.valuation ((a : K) - b) = 1 := by
    have := hx (C (a - b)) (C_ne_zero.mpr (sub_ne_zero.mpr hab))
    rwa [aeval_C, eq_ratCast, Rat.cast_sub] at this
  have hBaseMembership : P.instMulIdentityCard f - b ≠ 0 ∧ (P.instMulIdentityCard f - b)⁻¹ ∈ O := by
    have : ¬ O.valuation (P.instMulIdentityCard f - b) < 1 := fun h => by
      have h2 := valuationLtOne_60 h hG
      rw [show P.instMulIdentityCard f - b - (P.instMulIdentityCard f - a) = (a : K) - b by ring, hAlgebraMapIffValuation] at h2
      exact lt_irrefl _ h2
    rw [valuationIffMaximalIdeal, not_or, not_not] at this
    exact this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hs]
    ring
  have hSMemO : s ∈ O := by
    refine oMembership_5 (X ^ 3 - C (s ^ 3)) (monic_X_pow_sub_C _ (by norm_num)) (fun n => ?_) ?_
    · have h3 : s ^ 3 ∈ O := by
        rw [show s ^ 3 = (P.instMulIdentityCard f - a) * (P.instMulIdentityCard f - b)⁻¹ by rw [← hs]; field_simp [hBaseMembership.1]]
        exact mul_mem setInProof_4 hBaseMembership.2
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp [h3, O.one_mem]
    · rw [eval_sub, eval_pow, eval_X, eval_C, sub_self]
  obtain ⟨w, p, q, hw, hpq⟩ := hS _ (monicEqNatDegree_10 hf hd a) hsmImpl
  rw [derivative_sub, derivative_C, sub_zero] at hpq
  have e := congrArg P.instMulIdentityCard hpq
  rw [show P.instMulIdentityCard (p * (f - C (C a)) + q * derivative f) =
      P.instMulIdentityCard p * P.instMulIdentityCard (f - C (C a)) + P.instMulIdentityCard q * P.instMulIdentityCard (derivative f) by
        simp only [ComputableIrreducibleCondition.instMulIdentityCard, map_add, map_mul],
    subIdentity_202, show P.instMulIdentityCard (C w) = aeval P.x w from aevalAeval_C _ _ _] at e
  have hfy : P.instMulIdentityCard (derivative f) ≠ 0 ∧ (P.instMulIdentityCard (derivative f))⁻¹ ∈ O := by
    have : ¬ O.valuation (P.instMulIdentityCard (derivative f)) < 1 := fun h => by
      have h2 := Valuation.map_add_lt _ (valuationLtOne_22 (subalgebraMembership_6 P hq hxO hyO p) hG)
        (valuationLtOne_22 (subalgebraMembership_6 P hq hxO hyO q) h)
      rw [e, hx w hw] at h2
      exact lt_irrefl _ h2
    rw [valuationIffMaximalIdeal, not_or, not_not] at this
    exact this
  refine ⟨hyO, hSMemO, hfy.1, hfy.2, hs0, ?_⟩
  have hD := congrArg P.D₂ hs
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, derivativeIdentity_63, valueEqZero_1478, sub_zero,
    smul_eq_mul, nsmul_eq_mul] at hD
  rw [ComputableIrreducibleCondition.arithmeticEqMvPolynomial, P.dual.1, P.dual.2.2.1, one_mul, zero_mul, sub_zero,
    eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ hs0)) (pow_ne_zero _ hBaseMembership.1))]
  norm_num at hD
  linear_combination (P.instMulIdentityCard f - b) * hD - P.instMulIdentityCard (derivative f) * hs

end MvPolynomialPolynomialConstBallData

theorem natDegreeNatDegreeSubC (hS : SubmoduleColIdentityCondition) (hF : Frame) (hV : EndCondition) (hH : CharZeroValuationSubringCondition_27) : CharZeroBinaryPolynomialCondition := by
  intro K _ _ P s f A₁ A₂ B a b hK hf hab hs hsa hsbImpl h₁ h₂ hB O hO
  have hd : 0 < f.natDegree := by
    have := h₁.1
    rw [natDegree_sub_C] at this
    omega
  by_cases h0 : P.instMulIdentityCard f - a = 0 ∨ P.instMulIdentityCard f - b = 0
  · refine ⟨0, O.zero_mem, 0, O.zero_mem, 0, O.zero_mem, ?_⟩
    rcases h0 with h0 | h0 <;> simp [h0]
  rw [not_or] at h0
  obtain ⟨ha0, hb0Impl⟩ := h0
  have hq : ∀ q : ℚ, (q : K) ∈ O := oMembership_66 hO.2.choose_spec
  have hA : P.instMulIdentityCard (A₁ * A₂ * B) = P.instMulIdentityCard A₁ * P.instMulIdentityCard A₂ * P.instMulIdentityCard B := by simp only [ComputableIrreducibleCondition.instMulIdentityCard, map_mul]
  have hab' : (a : K) - b ≠ 0 := by rwa [sub_ne_zero, Ne, Rat.cast_inj]
  by_cases c1 : LeadInlCarrier O P.x ∧ O.valuation (P.instMulIdentityCard f - a) < 1
  · obtain ⟨hy, hSMemO, hfy, hAevalAeval_10, hs0, hj⟩ := aevalEqAlgebraMap hS P O f a b s hf hd hab hsa c1.1 c1.2 ha0 hs
    have hxO := bMemO_3 c1.1
    refine ⟨P.x, hxO, s, hSMemO, 27 * P.instMulIdentityCard (A₁ * A₂ * B) * (P.instMulIdentityCard f - b) ^ 3 *
      (P.instMulIdentityCard (derivative f))⁻¹ ^ 3 * (((a - b)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · refine mul_mem (mul_mem (mul_mem (mul_mem (by simp) (subalgebraMembership_6 P hq hxO hy _))
        (pow_mem (sub_mem (subalgebraMembership_6 P hq hxO hy _) (hq b)) _)) (pow_mem hAevalAeval_10 _)) (pow_mem (hq _) _)
    · rw [hj, ← hs]
      push_cast
      field_simp
      ring
  by_cases c2 : LeadInlCarrier O P.x ∧ O.valuation (P.instMulIdentityCard f - b) < 1
  · have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      rw [← hs]
      ring
    have hs' : s⁻¹ ^ 3 * (P.instMulIdentityCard f - a) = P.instMulIdentityCard f - b := by
      rw [← hs]
      field_simp
    obtain ⟨hy, hOMembership_3, hfy, hAevalAeval_10, ht0Impl, hj⟩ :=
      aevalEqAlgebraMap hS P O f b a s⁻¹ hf hd hab.symm hsbImpl c2.1 c2.2 hb0Impl hs'
    have hxO := bMemO_3 c2.1
    refine ⟨P.x, hxO, s⁻¹, hOMembership_3, 27 * P.instMulIdentityCard (A₁ * A₂ * B) * (P.instMulIdentityCard f - a) ^ 2 * (P.instMulIdentityCard f - b) *
      (P.instMulIdentityCard (derivative f))⁻¹ ^ 3 * (((b - a)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · have hfaImpl := sub_mem (subalgebraMembership_6 P hq hxO hy f) (hq a)
      have hfb := sub_mem (subalgebraMembership_6 P hq hxO hy f) (hq b)
      refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (by simp) (subalgebraMembership_6 P hq hxO hy _))
        (pow_mem hfaImpl _)) hfb) (pow_mem hAevalAeval_10 _)) (pow_mem (hq _) _)
    · have hba : (b : K) - a ≠ 0 := fun h => hab' (by linear_combination -h)
      rw [hj, ← hs']
      push_cast
      field_simp
      ring
  obtain ⟨u, hu, v, hvImpl, P', O', hx', hy', hc, hLinearIndependentGt⟩ := hF K P O hK hO
  have hfnImpl : ∀ g, P'.instMulIdentityCard g = algebraMap K _ (P.instMulIdentityCard g) := hahnSeriesCoeffSumEq (algebraMap K _) hx' hy'
  have hq' : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, ← ValuationSubring.mem_comap, hc]
    exact hq q
  have hpos : ∀ (c : ℚ) (A : BinaryPolynomialImpl), SmoothImpl (f - C (C c)) → TopologicalSpaceSpaceCondition_2 (f - C (C c)) A →
      (LeadInlCarrier O P.x → ¬ O.valuation (P.instMulIdentityCard f - c) < 1) →
        ∃ e ∈ O, P.instMulIdentityCard A / (P.instMulIdentityCard f - c) = e * P.arithmeticEqMvPolynomial u v := by
    intro c A hsmImpl gam_3 hnot
    apply hLinearIndependentGt
    rw [← subIdentity_202 P f c, map_div₀, ← hfnImpl, ← hfnImpl]
    by_cases hxF : LeadInlCarrier O' P'.x
    · refine hH _ P' O' _ A (monicEqNatDegree_10 hf hd c) hsmImpl gam_3 (comapNeTop hc hO.1) hxF ?_
      rw [hfnImpl, subIdentity_202, ← not_lt, comapIffValuation_13 hc]
      rw [hx'] at hxF
      exact hnot (aevalAevalAlgHomApply hc hxF)
    · exact hV _ P' O' _ A (monicEqNatDegree_10 hf hd c) hsmImpl gam_3 hq' hxF
  have n1 : LeadInlCarrier O P.x → ¬ O.valuation (P.instMulIdentityCard f - a) < 1 := fun hx h => c1 ⟨hx, h⟩
  obtain ⟨e₁, he₁, E₁⟩ := hpos a A₁ hsa h₁ n1
  obtain ⟨e₂, he₂, E₂⟩ := hpos a A₂ hsa h₂ n1
  obtain ⟨e₃, hOneBound_34, E₃⟩ := hpos b B hsbImpl hB fun hx h => c2 ⟨hx, h⟩
  refine ⟨u, hu, v, hvImpl, e₁ * e₂ * e₃, mul_mem (mul_mem he₁ he₂) hOneBound_34, ?_⟩
  rw [hA, show P.instMulIdentityCard A₁ * P.instMulIdentityCard A₂ * P.instMulIdentityCard B / ((P.instMulIdentityCard f - a) ^ 2 * (P.instMulIdentityCard f - b)) =
    P.instMulIdentityCard A₁ / (P.instMulIdentityCard f - a) * (P.instMulIdentityCard A₂ / (P.instMulIdentityCard f - a)) * (P.instMulIdentityCard B / (P.instMulIdentityCard f - b)) by
      rw [div_mul_div_comm, div_mul_div_comm, sq], E₁, E₂, E₃]
  ring

end FrameEndConditionCondition

theorem arithmeticDeduction_4 : FrameEndConditionCondition := FrameEndConditionCondition.natDegreeNatDegreeSubC
end Arithmetic.Deduction.RationalValues
