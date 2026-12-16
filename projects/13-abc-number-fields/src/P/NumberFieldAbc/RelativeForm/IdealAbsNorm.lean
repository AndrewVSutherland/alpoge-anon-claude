import P.NumberFieldAbc.RelativeForm.BelowFinitePlace
import P.NumberFieldAbc.RelativeForm.RangeHGdef

noncomputable section
namespace Arithmetic.RelativeForm
open NumberField IsDedekindDomain NNReal

namespace NumberFieldFinitePlaceCondition_11

private lemma withZeroMulIntIdentity_3 {e e' : ℝ≥0} (he : e ≠ 0) (heImpl : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal heImpl x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx,
        ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def heightOneSpectrum_10 (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma evalIdentity_21 (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) =
        FinitePlace.mk (heightOneSpectrum_10 Q) z ^ m := by
  have : Q.asIdeal.LiesOver (heightOneSpectrum_10 (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (heightOneSpectrum_10 (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have rEqZero : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(heightOneSpectrum_10 (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        Q.asIdeal
      (heightOneSpectrum_10 (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero rEqZero), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (heightOneSpectrum_10 (A := A) Q) Q z, map_pow,
    withZeroMulIntIdentity_3 (HeightOneSpectrum.absNorm_ne_zero (heightOneSpectrum_10 (A := A) Q)) _ rEqZero
        (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma wIdentity_34 (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end NumberFieldFinitePlaceCondition_11

open NumberFieldFinitePlaceCondition_11 in
theorem finitePlace_3 : NumberFieldFinitePlaceCondition_11 := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => wIdentity_34 w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := evalIdentity_21 (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (heightOneSpectrum_10 W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end Arithmetic.RelativeForm

end

namespace Arithmetic.RelativeForm

open NumberField IsDedekindDomain

namespace NumberFieldFinitePlaceCondition_14

theorem padicNormIdentity {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]

theorem maximalIdealLeIdeal {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q

end NumberFieldFinitePlaceCondition_14

open NumberFieldFinitePlaceCondition_14 in
theorem finitePlaceNormLtOneIffMem : NumberFieldFinitePlaceCondition_14 := by
  intro F _ _ P
  obtain ⟨q, hq, hMaximalIdealIdentity, hmem, hle⟩ := maximalIdealLeIdeal P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [padicNormIdentity]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr hMaximalIdealIdentity
  · rw [padicNormIdentity]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)

end Arithmetic.RelativeForm

noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

namespace ArithmeticRelativeFormCondition_18

theorem submoduleLeOne {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) :
    P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem expEqOne_8 {F : Type} [Field F] [NumberField F] (valuationAlgebraMap_6 : FInProof_3)
    (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(valuationAlgebraMap_6 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast,
      zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')

theorem logBound_52 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (valuationAlgebraMap_6 : FInProof_3) (hRP : NumberFieldFinitePlaceCondition_14) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
          (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (factorialLog d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, realInProof_31, -, hNatDegreeBound⟩ := hRP F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with hXIdentity_2
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) hNatDegreeBound
  set E : ℝ := Real.exp (e P * Real.log N) with hBallIdentity_2
  have hEMembership : P (algebraMap k F π) * E = 1 := by
    rw [hBallIdentity_2, ← he]; exact expEqOne_8 valuationAlgebraMap_6 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, hEMembership, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have hDLtQ : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have hprodImpl : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (submoduleLeOne P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq hDLtQ realInProof_31
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have hstepImpl : P (y * algebraMap k F π) * N ≤ P 1 :=
        (valuationAlgebraMap_6 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at hstepImpl
      have hPowLeJ_5 : Real.exp (factorialLog d x₀ e P) = E * N⁻¹ := by
        simp only [factorialLog, h, hc, and_self, ite_true]
        rw [← hXIdentity_2, hBallIdentity_2, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [hPowLeJ_5, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) =
                  P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right hstepImpl (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have hPowLeJ_5 : factorialLog d x₀ e P = e P * Real.log N := by
        simp only [factorialLog, h, hc, ite_true, ite_false]; ring
      rw [hPowLeJ_5, ← hBallIdentity_2, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (submoduleLeOne P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have hToRealEqENNReal : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have hPowLeJ_5 : Real.exp (factorialLog d x₀ e P) =
        E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [factorialLog, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hToRealEqENNReal,
        Real.exp_log hpos, ← hXIdentity_2, hBallIdentity_2]
      ring
    rw [hmax] at hA
    rw [hPowLeJ_5, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end ArithmeticRelativeFormCondition_18

open ArithmeticRelativeFormCondition_18 in
theorem algebraMapFinitePlace : ArithmeticRelativeFormCondition_18 := by
  intro logHeightInProof_8 valuationAlgebraMap_6 hRP orderInProof_40 hBallMembership_2 hTS hBallMembership k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (logHeightInProof_8 k F (algebraMap k F)).1
  choose π hπ using (logHeightInProof_8 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : FinitePlaceOrderCondition k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := hBallMembership k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, factorialLog d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := hBallMembership_2 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (logarithmicRadical x₀ + cfInProof F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (logarithmicRadical x₀ + cfInProof F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' coeEvalRingHom lmulCharpoly_4 hc hsym
    have hw' : w' = w P := (logHeightInProof_8 k F (algebraMap k F)).2.1 P w' (w P) coeEvalRingHom (hw P)
    subst hw'
    have hValueNeZero : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := orderInProof_40 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P)
        (hπ (w P)) lmulCharpoly_4 hc hsym
    exact logBound_52 valuationAlgebraMap_6 hRP d x₀ (valuationIdentity_5 x₀ u) e P (π (w P)) ((map_ne_zero _).2 hValueNeZero) rfl hA hB

end Arithmetic.RelativeForm

end

noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Arithmetic.One

private theorem valuationIdentityEqAlgebraMap_3 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : valuationIdentity_5 x₀ (π • u) = algebraMap k F π * valuationIdentity_5 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [valuationIdentity_5]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem valuationIdentityIdentity_22 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k)
    (f : MvPolynomial (Fin d) ℚ) :
    valuationIdentity_9 t (π • u) f = π * valuationIdentity_9 t u f := by
  simp only [valuationIdentity_9, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem valuationIdentityEqZero_17 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k)
    (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : valuationIdentity_9 t u f = 0 := by
  simp only [valuationIdentity_9, h, div_zero]

private theorem isNonarchimedeanInProof_6 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem oneBound_52 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (isNonarchimedeanInProof_6 v)

theorem idealAbsNorm_7 : ArithmeticVariantsCondition_19 := by
  intro hSB valuationAlgebraMap_6 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 hIsLocalRingEqBy hπ lmulCharpoly_4 hc hint
  obtain ⟨m, hm, hMvPolynomialEqZero_2⟩ := hIsLocalRingEqBy
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have inlInr : 0 < N := zero_lt_one.trans hN1
  have hProdEqProdNonneg : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have hInfinitePlace_5 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have hslImpl : P (valuationIdentity_5 x₀ u) * P (algebraMap k F π) = P (valuationIdentity_5 x₀ (π • u)) := by
    rw [valuationIdentityEqAlgebraMap_3, map_mul, mul_comm]
  by_cases hValueNeZero : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [hValueNeZero]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (hProdEqProdNonneg _) (hProdEqProdNonneg _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have hValuationDistinct_5 : w π = N⁻¹ := by
    rw [(valuationAlgebraMap_6 k w).1 π hValueNeZero, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := lmulCharpoly_4 π
  have hbound : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [valuationIdentityIdentity_22, hMvPolynomialEqZero_2]
    refine pow_le_one₀ (hInfinitePlace_5 _) ?_
    by_cases ha : MvPolynomial.aeval (lmulCharpoly k d x₀) f = 0
    · simp [valuationIdentityEqZero_17 _ _ _ ha]
    have h := hint f hf ha
    set L := valuationIdentity_9 (lmulCharpoly k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (oneBound_52          w o) (hInfinitePlace_5 _) inlInr.le
            _ = N := mul_one N
    rw [map_mul, hValuationDistinct_5]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 inlInr.le)
      _ = 1 := inv_mul_cancel₀ inlInr.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ
      (Or.inl (isNonarchimedeanInProof_6 P)) hbound
  refine ⟨by rw [hslImpl]; exact h1, fun q hq hDLtQ realInProof_31 => ?_⟩
  obtain ⟨h2aImpl, h2b⟩ := h2 q hq hDLtQ realInProof_31
  refine ⟨by rw [hslImpl]; exact h2aImpl, fun hx => ?_⟩
  rw [hslImpl]
  have hFactorialIdentity_13 : P (d.factorial : F) = 1 :=
    Arithmetic.RelativeForm.applyIntCastLeOneMapNeg F P.1 q d.factorial hq (isNonarchimedeanInProof_6 P) realInProof_31
      (by rw [hq.dvd_factorial, not_le]; exact hDLtQ)
  have hFactorialIdentity_15 : w (d.factorial : k) = 1 := by
    have h := hMvPolynomialEqZero_2 (d.factorial : k)
    rw [map_natCast, hFactorialIdentity_13] at h
    exact (pow_eq_one_iff_of_nonneg (hInfinitePlace_5 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [hMvPolynomialEqZero_2, map_mul, hValuationDistinct_5]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 inlInr.le) (hInfinitePlace_5 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 inlInr.le)
      _ = 1 := inv_mul_cancel₀ inlInr.ne'
  intro f hf ha
  have hordImpl : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f) =
      order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f) := by
    have hNeInProof : (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have hvImpl := (valuationAlgebraMap_6 k w).1 _ hNeInProof
    rw [map_mul, map_pow, hFactorialIdentity_15, one_pow, one_mul, (valuationAlgebraMap_6 k w).1 _ ha] at hvImpl
    have := zpow_right_injective₀ inlInr hN1.ne' hvImpl
    omega
  refine ⟨order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [hMvPolynomialEqZero_2, (valuationAlgebraMap_6 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [valuationIdentityIdentity_22, hMvPolynomialEqZero_2, show π * valuationIdentity_9 (lmulCharpoly k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f) : k) =
            π * (valuationIdentity_9 (lmulCharpoly k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f) : k)) by
          rw [hordImpl]; ring,
      map_mul, hValuationDistinct_5]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 inlInr.le) (hInfinitePlace_5 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 inlInr.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end Arithmetic.RelativeForm

end
