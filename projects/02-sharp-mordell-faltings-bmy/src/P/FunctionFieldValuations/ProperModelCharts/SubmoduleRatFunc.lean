import P.FunctionFieldValuations.ProperModelCharts.ExistsLift

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateMapAddLtTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x z : L}

theorem valuationLtOne_24 (P : valuationSubringInProof K L) {a b : L} (ha : P.1 a < 1) (hb : P.1 b ≤ 1) : P.1 (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt ha

theorem aevalAevalStrictBound (P : valuationSubringInProof K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    (H H' : K[X][Y]) :
    P.1 (aevalAeval x z (diagonalEqSubmoduleZMod (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H) < 1 ∧
      P.1 (aevalAeval x z (derivative (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H') < 1 := by
  have hx := oneBound_38 P ha
  have hz := oneBound_38 P hb
  constructor
  · convert P.1.map_add_lt (valuationLtOne_24 P ha (valuationLeMul_2 P hx hz (submoduleZModIdentity_7 H))) (valuationLtOne_24 P hb (valuationLeMul_2 P hx hz (submoduleZModIdentity_7 H'))) using 2
    simp only [arithmeticEq_11, addIdentity_555, mulEqAdd_66, subIdentity_181, derivativeIdentity_25, valueEqZero_539]
    simp
    ring
  · convert P.1.map_add_lt (valuationLtOne_24 P ha (valuationLeMul_2 P hx hz (derivative H)))
      (valuationLtOne_24 P hb (valuationLeMul_2 P hx hz (derivative H'))) using 2
    simp
    ring

theorem aevalAevalEqAlgebraMap (a b : K) (H H' : K[X][Y]) : aevalAeval x z (C (X - C a) * H + (Y - C (C b)) * H') =
    (x - algebraMap K L a) * aevalAeval x z H + (z - algebraMap K L b) * aevalAeval x z H' := by
  simp

theorem pEqAdd (P : valuationSubringInProof K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    {p : K[X][Y]} (hp : P.1 (aevalAeval x z p) < 1) : ∃ H H' : K[X][Y], p = C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨c, H, H', rfl⟩ := aevalIdentity_10 a b p
  have hx := oneBound_38 P ha
  have hz := oneBound_38 P hb
  have : c = 0 := by
    refine aEqB_14 P ?_ (by simpa using hp)
    convert P.1.map_add_lt (valuationLtOne_24 P ha (valuationLeMul_2 P hx hz H)) (valuationLtOne_24 P hb (valuationLeMul_2 P hx hz H')) using 2
    simp
    ring
  exact ⟨H, H', by simp [this]⟩

theorem iffMapEqOfSubLtMapSubSwap_2 (P : valuationSubringInProof K L) {a b : L} (h : P.1 (a - b) < 1) : P.1 a = 1 ↔ P.1 b = 1 :=
  ⟨fun e => (P.1.map_eq_of_sub_lt (((P.1.map_sub_swap _ _).trans_lt h).trans_eq e.symm)).trans e,
    fun e => (P.1.map_eq_of_sub_lt (h.trans_eq e.symm)).trans e⟩

def submoduleRatFunc_2 (A : Subring L) (P : valuationSubringInProof K L) : Subring L where
  carrier := {y | ∃ s ∈ A, P.1 s = 1 ∧ s * y ∈ A}
  mul_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert mul_mem m m' using 1; ring⟩
  add_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert add_mem (mul_mem ht m) (mul_mem hs m') using 1; ring⟩
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp, by simp⟩
  neg_mem' := fun ⟨s, hs, e, m⟩ => ⟨s, hs, e, by simpa using m⟩

theorem yMembership_32 {A : Subring L} {P : valuationSubringInProof K L} {y : L} (h : y ∈ A) : y ∈ submoduleRatFunc_2 A P := ⟨1, one_mem _, by simp, by simpa⟩

theorem mulInvCancelRightMem {A : Subring L} {P : valuationSubringInProof K L} {y : L} (h : y ∈ submoduleRatFunc_2 A P) (e : P.1 y = 1) : y⁻¹ ∈ submoduleRatFunc_2 A P := by
  obtain ⟨s, hs, e', m⟩ := h
  have : y ≠ 0 := fun z => by simp [z] at e
  exact ⟨_, m, by simp [e, e'], by rwa [mul_inv_cancel_right₀ this]⟩

theorem presheafMemLocalRing (P : valuationSubringInProof K L) (O : Subring L) (le : ∀ a ∈ O, P.1 a ≤ 1) (inv : ∀ a ∈ O, P.1 a = 1 → a⁻¹ ∈ O) {s : L}
    (s0 : s ≠ 0) (hs : P.1 s < 1) (gen : ∀ a ∈ O, P.1 a < 1 → a / s ∈ O) (n : ℕ) :
    ∀ p ∈ O, ∀ q ∈ O, q ≠ 0 → P.valuationIdentity q ≤ n → P.1 (p / q) ≤ 1 → p / q ∈ O := by
  induction n with
  | zero =>
    intro p hp q hq q0 o _
    rw [div_eq_mul_inv]
    exact mul_mem hp (inv q hq ((le q hq).eq_of_not_lt fun c => ((P.valuationIdentityPos q0).2 c).not_ge (by simpa using o)))
  | succ n ih =>
    intro p hp q hq q0 o h
    rcases (le q hq).eq_or_lt with e | l
    · rw [div_eq_mul_inv]; exact mul_mem hp (inv q hq e)
    have lp : P.1 p < 1 := by
      have := valuationLtOne_24 P l h
      rwa [mul_div_cancel₀ _ q0] at this
    have e := P.orderIdentity_2 (div_ne_zero q0 s0) s0
    rw [div_mul_cancel₀ _ s0] at e
    have := (P.valuationIdentityPos s0).2 hs
    rw [← div_div_div_cancel_right₀ s0] at h ⊢
    exact ih _ (gen p hp lp) _ (gen q hq l) (div_ne_zero q0 s0) (by omega) h

variable [IsAlgClosed K] [submoduleInProof_4 K L]

theorem smoothDetLog (P : valuationSubringInProof K L) (A : Subring L) (le : ∀ a ∈ A, P.1 a ≤ 1) (hc : ∀ a, algebraMap K L a ∈ A)
    (hx : x ∈ A) (hz : z ∈ A) (tr : Transcendental K x) {G : K[X][Y]} (hG : aevalAeval x z G = 0)
    (smImpl : P.1 (aevalAeval x z (diagonalEqSubmoduleZMod G)) = 1 ∨ P.1 (aevalAeval x z (derivative G)) = 1)
    (poly : ∀ a ∈ A, ∃ w ∈ A, P.1 w = 1 ∧ ∃ p : K[X][Y], w * a = aevalAeval x z p) {p q : L} (hp : p ∈ A) (hq : q ∈ A)
    (h : P.1 (p / q) ≤ 1) : p / q ∈ submoduleRatFunc_2 A P := by
  rcases eq_or_ne q 0 with rfl | q0
  · simp
  have ha := P.specMapIdentity (le x hx)
  have hb := P.specMapIdentity (le z hz)
  have mem : ∀ H : K[X][Y], aevalAeval x z H ∈ submoduleRatFunc_2 A P := fun H =>
    yMembership_32 (aevalAevalMemGen (R := ⊤) (fun a _ => hc a) hx hz fun _ _ => trivial)
  have hValueNonneg_29 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => transcendentalIffRange.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  obtain ⟨s, s0, hs, m, m'⟩ : ∃ s ≠ 0, P.1 s < 1 ∧ (x - algebraMap K L (P.ev x)) / s ∈ submoduleRatFunc_2 A P ∧
      (z - algebraMap K L (P.ev z)) / s ∈ submoduleRatFunc_2 A P := by
    obtain ⟨H, H', rfl⟩ := pEqAdd P ha hb (p := G) (by simp [hG])
    obtain ⟨d, d'⟩ := aevalAevalStrictBound P ha hb H H'
    rw [iffMapEqOfSubLtMapSubSwap_2 P d, iffMapEqOfSubLtMapSubSwap_2 P d'] at smImpl
    rw [aevalAevalEqAlgebraMap] at hG
    rcases smImpl with e | e
    · have n : aevalAeval x z H ≠ 0 := fun c => by rw [c] at e; simp at e
      have mvPowerSeriesConstantCoeff_5 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => by
        rw [c, zero_mul, add_zero] at hG; exact mul_ne_zero hValueNonneg_29 n hG
      refine ⟨_, mvPowerSeriesConstantCoeff_5, hb, ?_, by rw [div_self mvPowerSeriesConstantCoeff_5]; exact one_mem _⟩
      convert neg_mem (mul_mem (mem H') (mulInvCancelRightMem (mem H) e)) using 1
      field_simp
      linear_combination hG
    · have n : aevalAeval x z H' ≠ 0 := fun c => by rw [c] at e; simp at e
      refine ⟨_, hValueNonneg_29, ha, by rw [div_self hValueNonneg_29]; exact one_mem _, ?_⟩
      convert neg_mem (mul_mem (mem H) (mulInvCancelRightMem (mem H') e)) using 1
      field_simp
      linear_combination hG
  refine presheafMemLocalRing P _ ?_ (fun a => mulInvCancelRightMem) s0 hs ?_ (P.valuationIdentity q).toNat _ (yMembership_32 hp) _ (yMembership_32 hq) q0
    (Int.self_le_toNat _) h
  · rintro a ⟨t, -, e, ht⟩
    simpa [e] using le _ ht
  · rintro a ⟨t, ht, e, addBoundCls⟩ l
    obtain ⟨w, hw, e', r, hr⟩ := poly _ addBoundCls
    obtain ⟨H, H', rfl⟩ := pEqAdd P ha hb (p := r) (by rw [← hr]; simpa [e, e'] using l)
    rw [aevalAevalEqAlgebraMap] at hr
    have t0 : t ≠ 0 := fun c => by simp [c] at e
    have finsuppStrictBound : w ≠ 0 := fun c => by simp [c] at e'
    convert mul_mem (mul_mem (add_mem (mul_mem m (mem H)) (mul_mem m' (mem H'))) (mulInvCancelRightMem (yMembership_32 hw) e'))
      (mulInvCancelRightMem (yMembership_32 ht) e) using 1
    field_simp
    linear_combination hr

theorem algebraMapSubEqZero_2 (P : valuationSubringInProof K L) (hx : P.1 x ≤ 1) (hz : P.1 z ≤ 1) (tr : Transcendental K x) {G : K[X][Y]}
    (hG : ∀ p, aevalAeval x z p = 0 ↔ G ∣ p) (poly : ∀ y, P.1 y ≤ 1 → ∃ p q : K[X][Y],
      P.1 (aevalAeval x z q) = 1 ∧ aevalAeval x z q * y = aevalAeval x z p)
    (h : P.1 (aevalAeval x z (diagonalEqSubmoduleZMod G)) < 1) (h' : P.1 (aevalAeval x z (derivative G)) < 1) : False := by
  have ha := P.specMapIdentity hx
  have hb := P.specMapIdentity hz
  have hValueNonneg_29 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => transcendentalIffRange.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  have EvalEvalCondition := (hG G).2 dvd_rfl
  have key : ∀ H H' : K[X][Y], (x - algebraMap K L (P.ev x)) * aevalAeval x z H +
      (z - algebraMap K L (P.ev z)) * aevalAeval x z H' = 0 →
      P.1 (aevalAeval x z H) ≠ 1 ∧ P.1 (aevalAeval x z H') ≠ 1 := fun H H' e => by
    rw [← aevalAevalEqAlgebraMap, hG] at e
    obtain ⟨T, e⟩ := e
    obtain ⟨d, d'⟩ := aevalAevalStrictBound P ha hb H H'
    rw [Ne, Ne, ← iffMapEqOfSubLtMapSubSwap_2 P d, ← iffMapEqOfSubLtMapSubSwap_2 P d', e, arithmeticEq_11, mulEqAdd_66, derivative_mul]
    simp only [map_add (aevalAeval x z), map_mul (aevalAeval x z), EvalEvalCondition, zero_mul, add_zero]
    exact ⟨(valuationLtOne_24 P h (valuationLeMul_2 P hx hz T)).ne, (valuationLtOne_24 P h' (valuationLeMul_2 P hx hz T)).ne⟩
  rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (x - algebraMap K L (P.ev x))) with l | l
  · obtain ⟨p, q, e, r⟩ := poly (-(z - algebraMap K L (P.ev z)) / (x - algebraMap K L (P.ev x)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key p q (by rw [← r]; field_simp; ring)).2 e
  · have mvPowerSeriesConstantCoeff_5 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => hValueNonneg_29 (by simpa [c] using l)
    obtain ⟨p, q, e, r⟩ := poly (-(x - algebraMap K L (P.ev x)) / (z - algebraMap K L (P.ev z)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key q p (by rw [← r]; field_simp; ring)).1 e

end Arithmetic.FunctionFieldValuations.BivariateMapAddLtTheory
