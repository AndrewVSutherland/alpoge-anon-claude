import P.NumberFieldHouses.SlopeTwoReduction.Count
import P.NumberFieldHouses.SlopeTwoReduction.HjDsimp
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One
open NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open Arithmetic.Flat.SlopeTwoReduction.NumberFieldHeightOneSpectrum_6 (ordNonneg minLeValuationIdentity valuationIdentityIdentity_6 multiplicityEqLog valuationIdentityEqLog logEqInfinitePlace_3
  houseBound addBound_88 subLeMax)

namespace NumberFieldHeightOneSpectrum_6
variable {F : Type} [Field F] [NumberField F]

def intValuationEqExpNegMultiplicity (o : Fin 3 → ℕ) : Fin 3 :=
  if o 1 ≤ o 0 then (if o 2 ≤ o 0 then 0 else 2) else (if o 2 ≤ o 1 then 1 else 2)

def intValuationEqExpNegMultiplicity_2 (V : Fin 3 → ℝ) : Fin 3 :=
  if V 0 ≤ V 1 then (if V 0 ≤ V 2 then 0 else 2) else (if V 1 ≤ V 2 then 1 else 2)

theorem maxIdentity_216 (o : Fin 3 → ℕ) : o (intValuationEqExpNegMultiplicity o) = max (o 0) (max (o 1) (o 2)) := by
  unfold intValuationEqExpNegMultiplicity
  split_ifs <;> omega

theorem valueEqZero_95 {R : Type} [CommRing R] (a b : R) : aevalNeIdeal 0 a b = b := by simp [aevalNeIdeal, pNeNatDegree]

theorem subIdentity_328 {R : Type} [CommRing R] (a b : R) : aevalNeIdeal 1 a b = b - a := by simp [aevalNeIdeal, pNeNatDegree]

theorem zModEqFinsupp_2 {R : Type} [CommRing R] (a b : R) : aevalNeIdeal 2 a b = b + a := by simp [aevalNeIdeal, pNeNatDegree]

theorem orderIdentity_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuationIdentity v (x * y) = valuationIdentity v x + valuationIdentity v y := by
  unfold valuationIdentity
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy)

theorem ringOfIntegersCoeEqAlgebraMapEq_2 : ((2 : 𝓞 F) : F) = 2 := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]

theorem infinitePlaceNormEmbeddingEqEq_2 (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

theorem logBound_561 {P A B θ : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (h1 : P ≤ 2 * Real.exp θ)
    (h2 : P * P ≤ 8 * (A * B)) : 3 * Real.log P ≤ Real.log A + Real.log B + θ + 4 := by
  have e1 : Real.log (2 * Real.exp θ) = Real.log 2 + θ := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos θ).ne', Real.log_exp]
  have e2 : Real.log (8 * (A * B)) = 3 * Real.log 2 + (Real.log A + Real.log B) := by
    rw [Real.log_mul (by norm_num) (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have e3Impl : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP.ne' hP.ne']; ring
  have l1 := Real.log_le_log hP h1
  have l2Impl := Real.log_le_log (mul_pos hP hP) h2
  have h := Real.log_two_lt_d9
  rw [e1] at l1
  rw [e2, e3Impl] at l2Impl
  linarith

theorem idealLeValuationBound {P A B : ℝ} (hP : 0 ≤ P) (hA : P ≤ 3 * A) (hB : P ≤ 2 * B) : P * P ≤ 8 * (A * B) := by
  have hA0Impl : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h := mul_le_mul hA hB hP (by linarith)
  have e : 3 * A * (2 * B) = 6 * (A * B) := by ring
  nlinarith [mul_nonneg hA0Impl hB0]

theorem logBound_52 (V : Fin 3 → ℝ) (θ : ℝ) (hV : ∀ i, 0 < V i) (h0 : 2 * V 0 ≤ V 1 + V 2)
    (h1 : V 1 ≤ 2 * V 0 + V 2) (h2 : V 2 ≤ 2 * V 0 + V 1) (hθ : ∀ i, V i ≤ Real.exp θ) :
    3 * Real.log (max (V 1) (2 * V 0)) ≤
      Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (intValuationEqExpNegMultiplicity_2 V))) + 4 ∧
    Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (intValuationEqExpNegMultiplicity_2 V))) ≤ 3 * θ := by
  have hl : ∀ i, Real.log (V i) ≤ θ := fun i => (Real.log_le_iff_le_exp (hV i)).2 (hθ i)
  have hP : 0 < max (V 1) (2 * V 0) := lt_max_of_lt_left (hV 1)
  have e0 := hθ 0
  have e1 := hθ 1
  have hE := Real.exp_pos θ
  have hPe : max (V 1) (2 * V 0) ≤ 2 * Real.exp θ := max_le (by linarith) (by linarith)
  have analyticAtInProof := hl 0
  have l1 := hl 1
  have l2Impl := hl 2
  have p0 := hV 0
  have p1 := hV 1
  have p2 := hV 2
  unfold intValuationEqExpNegMultiplicity_2
  split_ifs with c1 c2 c3Impl <;> (try push_neg at *) <;>
    first
    | (have k := logBound_561 hP p2 p1 hPe (idealLeValuationBound hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := logBound_561 hP p0 p1 hPe (idealLeValuationBound hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := logBound_561 hP p2 p0 hPe (idealLeValuationBound hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)

end NumberFieldHeightOneSpectrum_6

open NumberFieldHeightOneSpectrum_6 in
theorem hjDsimp : NumberFieldHeightOneSpectrum_6 := by
  classical
  intro F _ _ x Δ θ a b hB
  obtain ⟨hx2, hl⟩ := hB.eq
  have hb : b ≠ 0 := by simpa [valueEqZero_95] using hl 0
  have hp : b - a ≠ 0 := by simpa [subIdentity_328] using hl 1
  have hc : b + a ≠ 0 := by simpa [zModEqFinsupp_2] using hl 2
  have h2 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hq : (2 * b : 𝓞 F) ≠ 0 := mul_ne_zero h2 hb
  have hCardIdentity_5 : ((2 * b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hq
  have hx : x = ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
    rw [eq_div_iff hCardIdentity_5, ← hx2]
    push_cast [ringOfIntegersCoeEqAlgebraMapEq_2]
    ring
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hz : 2 * b * (b - a) * (b + a) ≠ 0 := mul_ne_zero (mul_ne_zero hq hp) hc
  have hI : Ideal.span {2 * b * (b - a) * (b + a)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨T, yMemT⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v, v ∈ T ↔ 2 * b * (b - a) * (b + a) ∈ v.asIdeal :=
    ⟨(Ideal.finite_factors hI).toFinset, fun v => by
      rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
  have hHeightOneSpectrumAsIdeal_6 : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ∈ T := fun v h =>
    (yMemT v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)))
  have hHeightOneSpectrumAsIdeal_2 : ∀ v : HeightOneSpectrum (𝓞 F), 2 * b ∈ v.asIdeal → v ∈ T := fun v h =>
    (yMemT v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hHeightOneSpectrumAsIdeal_5 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ T := fun v h =>
    hHeightOneSpectrumAsIdeal_2 v (Ideal.mul_mem_left _ _ h)
  have hHeightOneSpectrumAsIdeal_4 : ∀ v : HeightOneSpectrum (𝓞 F), b - a ∈ v.asIdeal → v ∈ T := fun v h =>
    (yMemT v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hHeightOneSpectrumAsIdeal_3 : ∀ v : HeightOneSpectrum (𝓞 F), b + a ∈ v.asIdeal → v ∈ T := fun v h =>
    (yMemT v).2 (Ideal.mul_mem_left _ _ h)
  have submoduleSubmodule_2 : ∀ z : 𝓞 F, z ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ T) →
      ∑ v ∈ T, (valuationIdentity v z : ℝ) * eNNRealLeMetric v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) :=
    fun z hz hzT => (valuationIdentityEqLog hz T hzT).trans (logEqInfinitePlace_3 hz)
  have hSubmoduleSubmoduleIdentity_12 := submoduleSubmodule_2 b hb hHeightOneSpectrumAsIdeal_5
  have hSubmoduleSubmoduleIdentity_7 := submoduleSubmodule_2 (b - a) hp hHeightOneSpectrumAsIdeal_4
  have hSubmoduleSubmoduleIdentity_5 := submoduleSubmodule_2 (b + a) hc hHeightOneSpectrumAsIdeal_3
  have hValuationIdentityEqLog : ∑ v ∈ T, (valuationIdentity v (2 : 𝓞 F) : ℝ) * eNNRealLeMetric v = d * Real.log 2 := by
    rw [submoduleSubmodule_2 2 h2 hHeightOneSpectrumAsIdeal_6, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ringOfIntegersCoeEqAlgebraMapEq_2, infinitePlaceNormEmbeddingEqEq_2]
  have hwq : ∀ w : InfinitePlace F, w ((2 * b : 𝓞 F) : F) = 2 * w ((b : 𝓞 F) : F) := fun w => by
    rw [show ((2 * b : 𝓞 F) : F) = 2 * ((b : 𝓞 F) : F) by push_cast [ringOfIntegersCoeEqAlgebraMapEq_2]; ring, map_mul, infinitePlaceNormEmbeddingEqEq_2]
  have hpos : ∀ (w : InfinitePlace F) (z : 𝓞 F), z ≠ 0 → 0 < w (z : F) := fun w z hz =>
    w.pos_iff.mpr (by exact_mod_cast hz)
  have HH : d * AbcStatement.ht (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) +
      Real.log (Ideal.absNorm (Ideal.span {b - a, 2 * b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F))) := by
    have hunitInProof_7 := Arithmetic.F.finrankCastPos_2 F (b - a) (2 * b) hq
    unfold Arithmetic.F.normFinrank at hunitInProof_7
    rw [logEqInfinitePlace_3 hq] at hunitInProof_7
    rw [hunitInProof_7, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : max 1 (w (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F))) =
        max (w ((b - a : 𝓞 F) : F)) (w ((2 * b : 𝓞 F) : F)) / w ((2 * b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpos w _ hq).le, div_self (hpos w _ hq).ne', max_comm]
    rw [← mul_add, e, Real.log_div (lt_max_of_lt_right (hpos w _ hq)).ne' (hpos w _ hq).ne', hwq]
    ring
  have hspanImpl : Ideal.span {b - a, 2 * b} ≠ ⊥ := by
    intro h
    have hm : 2 * b ∈ Ideal.span {b - a, 2 * b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hq hm
  have supportMonomial := multiplicityEqLog hspanImpl T
    (fun v hvImpl => hHeightOneSpectrumAsIdeal_2 v ((Ideal.dvd_iff_le.mp hvImpl) (Ideal.subset_span (by simp))))
  have hmult : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {b - a, 2 * b}) = min (valuationIdentity v (b - a)) (valuationIdentity v (2 * b)) := by
    intro v
    have h1 : Ideal.span {b - a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h3 : Ideal.span {2 * b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h3]
    rfl
  simp only [hmult] at supportMonomial
  have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = v.intValuation (b - a) / v.intValuation (2 * b) ∧
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) =
        v.intValuation (b + a) / v.intValuation (2 * b) := by
    intro v
    have e : ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1 = ((-(b + a) : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
      rw [div_sub_one hCardIdentity_5]
      congr 1
      push_cast [ringOfIntegersCoeEqAlgebraMapEq_2]
      ring
    rw [e, map_div₀, map_div₀]
    refine ⟨?_, ?_⟩ <;>
      simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
  have cardInProof_125 : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ T := by
    intro v hvImpl
    by_contra hvT
    have h := mt (yMemT v).2 hvT
    have h3 : b + a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h1 : b - a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h0 : 2 * b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h0 h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    rw [e1, e2, h0, h1, h3, div_one] at hvImpl
    simp at hvImpl
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = 1 →
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) = 1 →
      valuationIdentity v (b - a) = valuationIdentity v (2 * b) ∧ valuationIdentity v (b + a) = valuationIdentity v (2 * b) := by
    intro v h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    have hqv : v.intValuation (2 * b) ≠ 0 := v.intValuation_ne_zero _ hq
    rw [e1, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hp,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h1
    rw [e2, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hc,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h3
    unfold valuationIdentity
    omega
  have hordImpl : ∀ v : HeightOneSpectrum (𝓞 F),
      valuationIdentity v (aevalNeIdeal (intValuationEqExpNegMultiplicity fun i => valuationIdentity v (aevalNeIdeal i a b)) a b) = max (valuationIdentity v b) (max (valuationIdentity v (b - a)) (valuationIdentity v (b + a))) ∧
      valuationIdentity v (2 * b) = valuationIdentity v 2 + valuationIdentity v b ∧
      min (valuationIdentity v (b - a)) (valuationIdentity v (b + a)) ≤ valuationIdentity v (2 * b) ∧
      min (valuationIdentity v (2 * b)) (valuationIdentity v (b - a)) ≤ valuationIdentity v (b + a) ∧
      min (valuationIdentity v (2 * b)) (valuationIdentity v (b + a)) ≤ valuationIdentity v (b - a) := by
    intro v
    refine ⟨?_, orderIdentity_2 v h2 hb, ?_, ?_, ?_⟩
    · have h := maxIdentity_216 (fun i => valuationIdentity v (aevalNeIdeal i a b))
      simp only [valueEqZero_95, subIdentity_328, zModEqFinsupp_2] at h
      exact h
    · have h := minLeValuationIdentity v hp hc (by rw [show b - a + (b + a) = 2 * b by ring]; exact hq)
      rwa [show b - a + (b + a) = 2 * b by ring] at h
    · have h := minLeValuationIdentity v hq (neg_ne_zero.mpr hp) (by rw [show 2 * b + -(b - a) = b + a by ring]; exact hc)
      rwa [valuationIdentityIdentity_6, show 2 * b + -(b - a) = b + a by ring] at h
    · have h := minLeValuationIdentity v hq (neg_ne_zero.mpr hc) (by rw [show 2 * b + -(b + a) = b - a by ring]; exact hp)
      rwa [valuationIdentityIdentity_6, show 2 * b + -(b + a) = b - a by ring] at h
  set S := T.filter (fun v => v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
    v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) with hSdef
  refine ⟨S, fun v => intValuationEqExpNegMultiplicity fun i => valuationIdentity v (aevalNeIdeal i a b),
    fun w => intValuationEqExpNegMultiplicity_2 fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F), ?_⟩
  dsimp only
  have hprime : ∀ v ∈ T,
      (valuationIdentity v b : ℝ) * eNNRealLeMetric v + (valuationIdentity v (b - a) : ℝ) * eNNRealLeMetric v + (valuationIdentity v (b + a) : ℝ) * eNNRealLeMetric v ≤
        (if v ∈ S then (valuationIdentity v (aevalNeIdeal (intValuationEqExpNegMultiplicity fun i => valuationIdentity v (aevalNeIdeal i a b)) a b) : ℝ) * eNNRealLeMetric v else 0) +
        3 * (((min (valuationIdentity v (b - a)) (valuationIdentity v (2 * b)) : ℕ) : ℝ) * eNNRealLeMetric v) + (valuationIdentity v (2 : 𝓞 F) : ℝ) * eNNRealLeMetric v ∧
      (if v ∈ S then (valuationIdentity v (aevalNeIdeal (intValuationEqExpNegMultiplicity fun i => valuationIdentity v (aevalNeIdeal i a b)) a b) : ℝ) * eNNRealLeMetric v else 0) ≤
        (valuationIdentity v b : ℝ) * eNNRealLeMetric v + (valuationIdentity v (b - a) : ℝ) * eNNRealLeMetric v + (valuationIdentity v (b + a) : ℝ) * eNNRealLeMetric v := by
    intro v hvImpl
    obtain ⟨hM, hu, u1, primrecGtUnpair, wittVector⟩ := hordImpl v
    have hm := ordNonneg v
    by_cases hvSImpl : v ∈ S
    · rw [if_pos hvSImpl]
      have n1 : valuationIdentity v b + valuationIdentity v (b - a) + valuationIdentity v (b + a) ≤
          valuationIdentity v (aevalNeIdeal (intValuationEqExpNegMultiplicity fun i => valuationIdentity v (aevalNeIdeal i a b)) a b) +
            3 * min (valuationIdentity v (b - a)) (valuationIdentity v (2 * b)) + valuationIdentity v (2 : 𝓞 F) := by
        rw [hM]; omega
      have n2Impl : valuationIdentity v (aevalNeIdeal (intValuationEqExpNegMultiplicity fun i => valuationIdentity v (aevalNeIdeal i a b)) a b) ≤
          valuationIdentity v b + valuationIdentity v (b - a) + valuationIdentity v (b + a) := by
        rw [hM]; omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      have r2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n2Impl) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1 r2
      constructor <;> linarith
    · rw [if_neg hvSImpl]
      rw [hSdef, Finset.mem_filter, not_and, not_or, not_not, not_not] at hvSImpl
      obtain ⟨e1, e2⟩ := hvSImpl hvImpl
      obtain ⟨f1, f2⟩ := hunit v e1 e2
      have n1 : valuationIdentity v b + valuationIdentity v (b - a) + valuationIdentity v (b + a) ≤
          3 * min (valuationIdentity v (b - a)) (valuationIdentity v (2 * b)) + valuationIdentity v (2 : 𝓞 F) := by
        omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1
      have q1Impl : (0 : ℝ) ≤ (valuationIdentity v b : ℝ) * eNNRealLeMetric v := mul_nonneg (Nat.cast_nonneg _) hm
      have q2Impl : (0 : ℝ) ≤ (valuationIdentity v (b - a) : ℝ) * eNNRealLeMetric v := mul_nonneg (Nat.cast_nonneg _) hm
      have q3Impl : (0 : ℝ) ≤ (valuationIdentity v (b + a) : ℝ) * eNNRealLeMetric v := mul_nonneg (Nat.cast_nonneg _) hm
      constructor <;> linarith
  have hLogIdentity_10 : ∑ v ∈ T, (if v ∈ S then (valuationIdentity v (aevalNeIdeal (intValuationEqExpNegMultiplicity fun i => valuationIdentity v (aevalNeIdeal i a b)) a b) : ℝ) * eNNRealLeMetric v
      else 0) = ∑ v ∈ S, (valuationIdentity v (aevalNeIdeal (intValuationEqExpNegMultiplicity fun i => valuationIdentity v (aevalNeIdeal i a b)) a b) : ℝ) * eNNRealLeMetric v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (hSdef ▸ h)).1, h⟩⟩
  have K1 := Finset.sum_le_sum fun v hvImpl => (hprime v hvImpl).1
  have K2 := Finset.sum_le_sum fun v hvImpl => (hprime v hvImpl).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at K1 K2
  rw [hLogIdentity_10] at K1 K2
  have hOverBound : ∀ w : InfinitePlace F,
      3 * ((w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F)))) ≤
        (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((aevalNeIdeal (intValuationEqExpNegMultiplicity_2 fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) +
        4 * (w.mult : ℝ) ∧
      (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((aevalNeIdeal (intValuationEqExpNegMultiplicity_2 fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) ≤
        3 * θ * (w.mult : ℝ) := by
    intro w
    have t0 : w ((2 * b : 𝓞 F) : F) ≤ w ((b - a : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((2 * b : 𝓞 F) : F) = ((b - a : 𝓞 F) : F) + ((b + a : 𝓞 F) : F) by push_cast [ringOfIntegersCoeEqAlgebraMapEq_2]; ring]
      exact addBound_88 w _ _
    have t1 : w ((b - a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((b - a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b + a : 𝓞 F) : F) by push_cast [ringOfIntegersCoeEqAlgebraMapEq_2]; ring]
      exact subLeMax w _ _
    have t2 : w ((b + a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b - a : 𝓞 F) : F) := by
      rw [show ((b + a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b - a : 𝓞 F) : F) by push_cast [ringOfIntegersCoeEqAlgebraMapEq_2]; ring]
      exact subLeMax w _ _
    rw [hwq] at t0 t1 t2
    have hV : ∀ i, 0 < (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) i := fun i => hpos w _ (hl i)
    have hθ : ∀ i, (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) i ≤ Real.exp θ := fun i =>
      ((houseBound w _).trans (le_max_right 1 _)).trans
        ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 (hB.le.2 i))
    have s0 : 2 * (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 0 ≤
        (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 1 + (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 2 := by
      simp only [valueEqZero_95, subIdentity_328, zModEqFinsupp_2]; exact t0
    have s1 : (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 1 ≤
        2 * (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 0 + (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 2 := by
      simp only [valueEqZero_95, subIdentity_328, zModEqFinsupp_2]; exact t1
    have s2 : (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 2 ≤
        2 * (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 0 + (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) 1 := by
      simp only [valueEqZero_95, subIdentity_328, zModEqFinsupp_2]; exact t2
    obtain ⟨k1Impl, k2Impl⟩ := logBound_52 (fun i => w ((aevalNeIdeal i a b : 𝓞 F) : F)) θ hV s0 s1 s2 hθ
    simp only [valueEqZero_95, subIdentity_328, zModEqFinsupp_2] at k1Impl k2Impl
    have m1 := mul_le_mul_of_nonneg_left k1Impl (hmn w)
    have prodEqMul := mul_le_mul_of_nonneg_left k2Impl (hmn w)
    constructor <;> linarith
  have L1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (hOverBound w).1
  have L2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (hOverBound w).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at L1 L2
  rw [hsum] at L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.log_two_lt_d9
    have hDPos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
    have h' : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) hDPos.le
    linarith
  · linarith
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}.Finite :=
      T.finite_toSet.subset fun v hvImpl => cardInProof_125 v hvImpl
    have hLogarithmicRadicalEqBy : d * AbcStatement.logarithmicRadical (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      have hd0Impl : d ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      unfold AbcStatement.logarithmicRadical
      rw [← hd, mul_comm, div_mul_cancel₀ _ hd0Impl]
      rfl
    rw [hLogarithmicRadicalEqBy, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hvImpl => ?_) (fun v _ _ => ordNonneg v)
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (hSdef ▸ hvImpl)).2
  · have hΔ : Δ ≠ 0 := hB.mem.2.2.1
    have hIdealDistinct_11 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, memU⟩ : ∃ U : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ U ↔ Δ ∈ v.asIdeal :=
      ⟨(Ideal.finite_factors hIdealDistinct_11).toFinset, fun v => by
        rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
    calc ∑ v ∈ S, (valuationIdentity v Δ : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S ∪ U, (valuationIdentity v Δ : ℝ) * eNNRealLeMetric v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (ordNonneg v))
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Δ : F)) :=
          (valuationIdentityEqLog hΔ _ (fun v h => Finset.mem_union_right _ ((memU v).2 h))).trans (logEqInfinitePlace_3 hΔ)
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight Δ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hpos w Δ hΔ) ((houseBound w _).trans (le_max_right 1 _))) (hmn w)
      _ = d * varLocalHeight Δ := by rw [← Finset.sum_mul, hsum]

end Arithmetic.Flat.One
