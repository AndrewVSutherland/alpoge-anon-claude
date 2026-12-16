import P.NumberFieldHouses.SlopeTwoReduction.Count
import P.NumberFieldHouses.SlopeTwoReduction.ArithmeticAllDegreesForm2
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos
import P.AbcRelativeForms.TowerExponentBounds.ValueNonnegUnfold

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One
open NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace FactorialOrderCondition_2

variable {F : Type} [Field F] [NumberField F]

theorem orderIffIdeal (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (k : ℕ) :
    z ∈ v.asIdeal ^ k ↔ k ≤ valuationIdentity v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, valuationIdentity]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem orderIdentity_2 (v : HeightOneSpectrum (𝓞 F)) {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) :
    valuationIdentity v (x * z) = valuationIdentity v x + valuationIdentity v z := by
  have hxz : x * z ≠ 0 := mul_ne_zero hx hz
  apply le_antisymm
  · by_contra h
    push_neg at h
    have h1 : x * z ∈ v.asIdeal ^ (valuationIdentity v x + valuationIdentity v z + 1) := (orderIffIdeal v hxz _).2 h
    have hx1 : x ∉ v.asIdeal ^ (valuationIdentity v x + 1) := fun hm => by
      have := (orderIffIdeal v hx _).1 hm; omega
    have hz1Impl : z ∉ v.asIdeal ^ (valuationIdentity v z + 1) := fun hm => by
      have := (orderIffIdeal v hz _).1 hm; omega
    have hp := HeightOneSpectrum.prime v
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h1
    have hxs : ¬ v.asIdeal ^ (valuationIdentity v x + 1) ∣ Ideal.span {x} := fun hd => hx1 (Ideal.dvd_span_singleton.1 hd)
    have hzs : ¬ v.asIdeal ^ (valuationIdentity v z + 1) ∣ Ideal.span {z} := fun hd => hz1Impl (Ideal.dvd_span_singleton.1 hd)
    have hxd : v.asIdeal ^ valuationIdentity v x ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 ((orderIffIdeal v hx _).2 le_rfl)
    have distMvPolynomial : v.asIdeal ^ valuationIdentity v z ∣ Ideal.span {z} := Ideal.dvd_span_singleton.2 ((orderIffIdeal v hz _).2 le_rfl)
    obtain ⟨A, hA⟩ := hxd
    obtain ⟨B, hB⟩ := distMvPolynomial
    rw [hA, hB, show valuationIdentity v x + valuationIdentity v z + 1 = valuationIdentity v x + valuationIdentity v z + 1 from rfl] at h1
    have hA' : ¬ v.asIdeal ∣ A := fun hd => hxs (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ hd)
    have hB' : ¬ v.asIdeal ∣ B := fun hd => hzs (by rw [hB, pow_succ]; exact mul_dvd_mul_left _ hd)
    have h2 : v.asIdeal ^ (valuationIdentity v x + valuationIdentity v z) * v.asIdeal ∣ v.asIdeal ^ (valuationIdentity v x + valuationIdentity v z) * (A * B) := by
      rw [← pow_succ]; convert h1 using 1; ring
    have hNeInProof : v.asIdeal ^ (valuationIdentity v x + valuationIdentity v z) ≠ 0 := pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have h3 := (mul_dvd_mul_iff_left hNeInProof).1 h2
    rcases hp.dvd_or_dvd h3 with h4 | h4
    · exact hA' h4
    · exact hB' h4
  · rw [← orderIffIdeal v hxz, pow_add]
    exact Ideal.mul_mem_mul ((orderIffIdeal v hx _).2 le_rfl) ((orderIffIdeal v hz _).2 le_rfl)

theorem orderIdentity_3 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) : valuationIdentity v (x ^ k) = k * valuationIdentity v x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    by_contra h
    have := (orderIffIdeal v one_ne_zero 1).2 (by omega)
    rw [pow_one] at this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  | succ k ih => rw [pow_succ, orderIdentity_2 v (pow_ne_zero _ hx) hx, ih]; ring

theorem cMemAsIdeal (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ∃ c : 𝓞 F, c ∈ v.asIdeal ^ k ∧ c ∉ v.asIdeal ^ (k + 1) :=
  SetLike.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self k))

theorem valuationIdentityEqK (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} {k : ℕ} (hz : z ≠ 0) (hc : c ∈ v.asIdeal ^ k)
    (hc' : c ∉ v.asIdeal ^ (k + 1)) (h : z - c ∈ v.asIdeal ^ (k + 1)) : valuationIdentity v z = k := by
  have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have h1 : z ∈ v.asIdeal ^ k := by
    have := Ideal.add_mem _ (hle h) hc
    rwa [sub_add_cancel] at this
  have h2 : z ∉ v.asIdeal ^ (k + 1) := fun hm => hc' (by
    have := Ideal.sub_mem _ hm h
    rwa [sub_sub_cancel] at this)
  have a1 := (orderIffIdeal v hz _).1 h1
  have a2 : ¬ k + 1 ≤ valuationIdentity v z := fun hh => h2 ((orderIffIdeal v hz _).2 hh)
  omega

theorem asIdealDvdIdeal_3 (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) :
    v.asIdeal ^ valuationIdentity v z ∣ Ideal.span {z} :=
  Ideal.dvd_span_singleton.2 ((orderIffIdeal v hz _).2 le_rfl)

theorem isCoprimeMaximalIdeal {v w : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (a b : ℕ) :
    IsCoprime (v.asIdeal ^ a) (w.asIdeal ^ b) := by
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => h (HeightOneSpectrum.ext e)

theorem prodMemAsIdeal (S : Finset (HeightOneSpectrum (𝓞 F))) (k : HeightOneSpectrum (𝓞 F) → ℕ) (J : Ideal (𝓞 F))
    (h : ∀ v ∈ S, v.asIdeal ^ k v ∣ J) : ∏ v ∈ S, v.asIdeal ^ k v ∣ J :=
  Finset.prod_dvd_of_coprime (fun v _ w _ hvw => isCoprimeMaximalIdeal hvw _ _) h

theorem xDvdZ {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ v, valuationIdentity v x ≤ valuationIdentity v z) : x ∣ z := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hs
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})).Finite
  · rw [finprod_eq_prod _ hfin] at hfac
    rw [← hfac]
    exact prodMemAsIdeal _ (fun v => valuationIdentity v x) _ fun v _ => Ideal.dvd_span_singleton.2 ((orderIffIdeal v hz _).2 (h v))
  · rw [finprod_of_infinite_mulSupport hfin] at hfac
    rw [← hfac]
    exact one_dvd _

theorem valueNonneg_135 (w : InfinitePlace F) (x : F) : 0 ≤ w x := w.1.nonneg x

theorem valuationIdentityLeLog (S : Finset (HeightOneSpectrum (𝓞 F))) {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ v ∈ S, (valuationIdentity v z : ℝ) * eNNRealLeMetric v ≤ Real.log (Ideal.absNorm (Ideal.span {z})) := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hRangeNotMem := prodMemAsIdeal S (fun v => valuationIdentity v z) _ fun v _ => asIdealDvdIdeal_3 v hz
  have hpos : 0 < Ideal.absNorm (Ideal.span {z}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hRangeNotMem)
  rw [map_prod] at hN
  simp only [map_pow] at hN
  have hvImpl : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v => by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (valuationIdentity v z : ℝ) * eNNRealLeMetric v = Real.log (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ valuationIdentity v z) := by
        rw [Real.log_prod (fun v _ => (pow_pos (hvImpl v) _).ne')]
        exact Finset.sum_congr rfl fun v _ => by rw [Real.log_pow, eNNRealLeMetric]
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (hvImpl v) _) (by exact_mod_cast hN)

theorem logLeMax_2 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {z})) ≤ finrank ℚ F * varLocalHeight z := by
  obtain ⟨-, h1, -, -, h2⟩ := BinaryForms.DataImpl.finrankFinrankPos_5 F z z hz hz
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

theorem endInProof_5 : varLocalHeight (1 : 𝓞 F) = 0 := by simp [varLocalHeight, NumberField.house]

theorem powLeMul (x : 𝓞 F) (k : ℕ) : varLocalHeight (x ^ k) ≤ k * varLocalHeight x := by
  induction k with
  | zero => simp [endInProof_5]
  | succ k ih =>
    rw [pow_succ]
    have := (Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F (x ^ k) x).1
    push_cast
    linarith

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

theorem houseLeB (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem logBound_46 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    varLocalHeight z ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le hB (houseLeB _ B (by linarith) h))

theorem posLogBound_3 (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ varLocalHeight z := by
  rw [Real.posLog_eq_log_max_one (valueNonneg_135 w _)]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (houseBound w _))

theorem posLogBound_4 (x : ℝ) (k : ℕ) : Real.posLog (x ^ k) ≤ k * Real.posLog x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Real.posLog_mul (x := x ^ k) (y := x)
    push_cast
    linarith

theorem logEqInfinitePlace_3 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem infinitePlaceLeFinrank_5 (z : 𝓞 F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F)) ≤ finrank ℚ F * varLocalHeight z := by
  calc _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (posLogBound_3 w z) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem infinitePlaceLeFinrank_9 {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F))⁻¹ ≤ finrank ℚ F * varLocalHeight z := by
  have h1 : ∀ w : InfinitePlace F, Real.posLog (w (z : F))⁻¹ = Real.posLog (w (z : F)) - Real.log (w (z : F)) :=
    fun w => by have := Real.posLog_sub_posLog_inv (x := w (z : F)); linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
    rw [← logEqInfinitePlace_3 hz]
    obtain ⟨h0, -, -, -, h3⟩ := BinaryForms.DataImpl.finrankFinrankPos_5 F z z hz hz
    rw [h3]
    exact mul_nonneg (Nat.cast_nonneg _) h0
  linarith [infinitePlaceLeFinrank_5 z]

end FactorialOrderCondition_2

open FactorialOrderCondition_2 in
theorem hLdefSubmoduleZMod : FactorialOrderCondition_2 := by
  intro hP F _ _ x Δ θ a b r f S y hb hf hS
  have he1 : 1 ≤ f.e := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · exact Nat.le_add_left 1 _
  have hw : f.expBound = ![4, 8 * f.e + 9, 12 * f.e + 8] := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · rfl
  set l : 𝓞 F := aevalNeIdeal f.1 a b with hl
  have hAlgebraMapNeZero : l ≠ 0 := hb.eq.2 f.1
  obtain ⟨-, -, hValueNonneg_26, hθ⟩ := hb.mem
  have hPosLog_2 : varLocalHeight l ≤ θ := hb.le.2 f.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set L := Real.log (3 * finrankExp F) with hLdef
  have hμ : 1 ≤ 3 * finrankExp F := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h2 : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp (valueNonneg_11 F)
    unfold finrankExp
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg hμ
  have hP0 : 0 ≤ varLocalHeight Δ := valueNonneg_7 Δ
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_natCast_nonneg _
  have hFinrankEqBy_37 : ∑ v ∈ S, (y v : ℝ) * eNNRealLeMetric v ≤ finrank ℚ F * θ := by
    calc ∑ v ∈ S, (y v : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S, (valuationIdentity v l : ℝ) * eNNRealLeMetric v := by
          refine Finset.sum_le_sum fun v hvImpl => mul_le_mul_of_nonneg_right ?_ (hENNRealGt v)
          have h1 := (hS v hvImpl).2.2
          have h2 : y v ≤ f.e * y v := Nat.le_mul_of_pos_left _ he1
          exact_mod_cast h2.trans h1
      _ ≤ Real.log (Ideal.absNorm (Ideal.span {l})) := valuationIdentityLeLog S hAlgebraMapNeZero
      _ ≤ finrank ℚ F * varLocalHeight l := logLeMax_2 hAlgebraMapNeZero
      _ ≤ finrank ℚ F * θ := mul_le_mul_of_nonneg_left hPosLog_2 hd.le
  choose c hc using fun (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) => cMemAsIdeal v k
  have hIdealDistinct_15 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Y, hY0Impl, hRangeIffAeval, hIdealSpan_4, topInProof_64⟩ := hP F S (fun v => c v (y v)) (fun v => y v + 1) (Ideal.span {Δ}) 0
      (2 * θ + varLocalHeight Δ) hIdealDistinct_15 (by
        have h1 : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * eNNRealLeMetric v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v hvImpl => ?_
          have : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v hvImpl).1
          push_cast
          nlinarith [hENNRealGt v]
        have h2 := logLeMax_2 hValueNonneg_26
        simp only [map_zero, Real.posLog_zero, mul_zero, Finset.sum_const_zero, add_zero]
        nlinarith)
  have hValuationIdentityIdentity_7 : ∀ v ∈ S, valuationIdentity v Y = y v := fun v hvImpl =>
    valuationIdentityEqK v hY0Impl (hc v (y v)).1 (hc v (y v)).2 (hRangeIffAeval v hvImpl)
  have hCardEqBy_4 : varLocalHeight Y ≤ L + (2 * θ + varLocalHeight Δ) := by
    have hB : 1 ≤ 3 * finrankExp F * Real.exp (2 * θ + varLocalHeight Δ) := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * θ + varLocalHeight Δ)
      nlinarith
    have := logBound_46 hB fun w => by
      have h := topInProof_64 w
      simp only [map_zero, max_eq_left (zero_le_one' ℝ), mul_one] at h
      exact h
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have hPosLog_3 : Δ ∣ Y := xDvdZ hValueNonneg_26 hY0Impl fun v => by
    by_cases hvImpl : v ∈ S
    · rw [hValuationIdentityIdentity_7 v hvImpl]; exact (hS v hvImpl).2.1
    · exact (orderIffIdeal v hY0Impl _).1 (hIdealSpan_4 v hvImpl _ (asIdealDvdIdeal_3 v hValueNonneg_26))
  have hPowNePowNeZero_17 : Y ^ f.e ≠ 0 := pow_ne_zero _ hY0Impl
  have hPowNeMulNeZero_4 : Δ * Y ^ f.e ≠ 0 := mul_ne_zero hValueNonneg_26 hPowNePowNeZero_17
  have edgeInProof_8 : (Y : F) ≠ 0 := by exact_mod_cast hY0Impl
  set η : F := (l : F) / (Y : F) ^ f.e with hη
  set ν : ℝ := 3 * θ + varLocalHeight Δ + 2 * f.e * varLocalHeight Y with hν
  have hSubmoduleBound_3 : Ideal.span {Δ * Y ^ f.e} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hInfinitePlaceBound_6 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w η) ≤
      finrank ℚ F * varLocalHeight l + f.e * (finrank ℚ F * varLocalHeight Y) := by
    have h1 : ∀ w : InfinitePlace F,
        Real.posLog (w η) ≤ Real.posLog (w (l : F)) + f.e * Real.posLog (w (Y : F))⁻¹ := fun w => by
      rw [hη, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
      have := posLogBound_4 (w (Y : F))⁻¹ f.e
      have := Real.posLog_mul (x := w (l : F)) (y := (w (Y : F))⁻¹ ^ f.e)
      linarith
    have hi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
    calc _ ≤ ∑ w : InfinitePlace F, ((w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ((w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹)) := Finset.sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_left (h1 w) (Nat.cast_nonneg (α := ℝ) w.mult)
            linarith
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
            have := infinitePlaceLeFinrank_5 l
            have := mul_le_mul_of_nonneg_left (infinitePlaceLeFinrank_9 hY0Impl) hi
            linarith
  obtain ⟨n, hn0Impl, hnS, hExpIdentity_24, hValuationLeOne⟩ := hP F S (fun v => c v (valuationIdentity v Δ)) (fun v => valuationIdentity v Δ + 1)
      (Ideal.span {Δ * Y ^ f.e}) η ν hSubmoduleBound_3 (by
        have h1 : ∑ v ∈ S, ((valuationIdentity v Δ + 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * eNNRealLeMetric v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v hvImpl => ?_
          have h1 : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v hvImpl).1
          have h2 : (valuationIdentity v Δ : ℝ) ≤ y v := by exact_mod_cast (hS v hvImpl).2.1
          push_cast
          nlinarith [hENNRealGt v]
        have h2 := logLeMax_2 hPowNeMulNeZero_4
        have h3 : varLocalHeight (Δ * Y ^ f.e) ≤ varLocalHeight Δ + f.e * varLocalHeight Y := by
          have := (Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F Δ (Y ^ f.e)).1
          have := powLeMul Y f.e
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hd.le
        have h5 := mul_le_mul_of_nonneg_left hPosLog_2 hd.le
        rw [hν]
        nlinarith)
  have hValuationIdentityIdentity_55 : ∀ v ∈ S, valuationIdentity v n = valuationIdentity v Δ := fun v hvImpl =>
    valuationIdentityEqK v hn0Impl (hc v (valuationIdentity v Δ)).1 (hc v (valuationIdentity v Δ)).2 (hnS v hvImpl)
  have hValuationIdentityIdentity_32 : ∀ v ∉ S, valuationIdentity v Δ + f.e * valuationIdentity v Y ≤ valuationIdentity v n := fun v hvImpl => by
    have := (orderIffIdeal v hn0Impl _).1 (hExpIdentity_24 v hvImpl _ (asIdealDvdIdeal_3 v hPowNeMulNeZero_4))
    rwa [orderIdentity_2 v hValueNonneg_26 hPowNePowNeZero_17, orderIdentity_3 v hY0Impl] at this
  have hdivImpl : Y ^ f.e ∣ n * l := xDvdZ hPowNePowNeZero_17 (mul_ne_zero hn0Impl hAlgebraMapNeZero) fun v => by
    rw [orderIdentity_3 v hY0Impl, orderIdentity_2 v hn0Impl hAlgebraMapNeZero]
    by_cases hvImpl : v ∈ S
    · rw [hValuationIdentityIdentity_7 v hvImpl]
      have := (hS v hvImpl).2.2
      generalize f.e * y v = P at *
      omega
    · have := hValuationIdentityIdentity_32 v hvImpl
      generalize f.e * valuationIdentity v Y = P at *
      omega
  obtain ⟨E, hE⟩ := hdivImpl
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero hn0Impl hAlgebraMapNeZero hE
  have hEord : ∀ v, valuationIdentity v n + valuationIdentity v l = f.e * valuationIdentity v Y + valuationIdentity v E := fun v => by
    have := congrArg (valuationIdentity v) hE
    rwa [orderIdentity_2 v hn0Impl hAlgebraMapNeZero, orderIdentity_2 v hPowNePowNeZero_17 hE0, orderIdentity_3 v hY0Impl] at this
  have hTotalDegreeLeE : Δ ∣ E := xDvdZ hValueNonneg_26 hE0 fun v => by
    have h1 := hEord v
    by_cases hvImpl : v ∈ S
    · rw [hValuationIdentityIdentity_55 v hvImpl, hValuationIdentityIdentity_7 v hvImpl] at h1
      have := (hS v hvImpl).2.2
      generalize f.e * y v = P at *
      omega
    · have := hValuationIdentityIdentity_32 v hvImpl
      generalize f.e * valuationIdentity v Y = P at *
      omega
  have hPowBound_105 : Δ ∣ n := xDvdZ hValueNonneg_26 hn0Impl fun v => by
    by_cases hvImpl : v ∈ S
    · rw [hValuationIdentityIdentity_55 v hvImpl]
    · have := hValuationIdentityIdentity_32 v hvImpl
      omega
  have hB : 1 ≤ 3 * finrankExp F * Real.exp ν := by
    have : 0 ≤ ν := by
      rw [hν]
      have := valueNonneg_7 Y
      positivity
    have := Real.one_le_exp this
    nlinarith
  have hLogBound_43 : Real.log (3 * finrankExp F * Real.exp ν) = L + ν := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hnle : varLocalHeight n ≤ L + ν := by
    rw [← hLogBound_43]
    exact logBound_46 hB fun w =>
      le_trans (le_mul_of_one_le_right (valueNonneg_135 w _) (le_max_left _ _)) (hValuationLeOne w)
  have hEF : (E : F) = (n : F) * η := by
    have h : ((n * l : 𝓞 F) : F) = ((Y ^ f.e * E : 𝓞 F) : F) := by rw [hE]
    push_cast at h
    rw [hη, mul_div_assoc', eq_div_iff (pow_ne_zero _ edgeInProof_8), h]
    ring
  have hEle : varLocalHeight E ≤ L + ν := by
    rw [← hLogBound_43]
    refine logBound_46 hB fun w => le_trans ?_ (hValuationLeOne w)
    rw [hEF, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (valueNonneg_135 w _)
  have hi0Impl : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
  have hprodImpl : (f.e : ℝ) * varLocalHeight Y ≤ f.e * (L + 2 * θ + varLocalHeight Δ) := mul_le_mul_of_nonneg_left (by linarith) hi0Impl
  have hAddEqMulLeMulOfNonnegLeft : (f.e : ℝ) * (L + varLocalHeight Δ) ≤ f.e * (θ / 32) := mul_le_mul_of_nonneg_left (by linarith) hi0Impl
  have hMulEqMulNonneg_83 : 0 ≤ (f.e : ℝ) * θ := mul_nonneg hi0Impl hValuePos_26
  have hν' : L + ν ≤ (8 * f.e + 9) * θ := by rw [hν]; nlinarith
  refine ⟨![Y, E, n], ?_, fun v hvImpl => ⟨hValuationIdentityIdentity_7 v hvImpl, hValuationIdentityIdentity_55 v hvImpl⟩⟩
  unfold ExpBoundCondition
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    fin_cases k
    · show Y ≠ 0 ∧ Δ ∣ Y ∧ varLocalHeight Y ≤ ((4 : ℕ) : ℝ) * θ
      refine ⟨hY0Impl, hPosLog_3, ?_⟩
      push_cast
      linarith
    · show E ≠ 0 ∧ Δ ∣ E ∧ varLocalHeight E ≤ ((8 * f.e + 9 : ℕ) : ℝ) * θ
      refine ⟨hE0, hTotalDegreeLeE, ?_⟩
      push_cast
      linarith
    · show n ≠ 0 ∧ Δ ∣ n ∧ varLocalHeight n ≤ ((12 * f.e + 8 : ℕ) : ℝ) * θ
      refine ⟨hn0Impl, hPowBound_105, ?_⟩
      push_cast
      nlinarith
  · show n * aevalNeIdeal f.1 a b = Y ^ f.e * E
    exact hE

end Arithmetic.Flat.One
