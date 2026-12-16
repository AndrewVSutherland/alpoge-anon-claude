module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition
public import P.DiophantineApplications.SuperellipticHeights.LogBound
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum2

@[expose] public section

namespace Corollaries.PowSubOneDvdDifferentIdealAuxMapTheory

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module

section FiniteDimensionalSubalgebraCondition

variable {K : Type} [Field K] [NumberField K]

theorem maximalIdealEqWithZero (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-vAdd v x) := by
  rw [vAdd, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr hx

theorem vAddIdentity_2 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x * y) = vAdd v x + vAdd v y := by
  rw [vAdd, vAdd, vAdd, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hy)]
  ring

theorem vAddIdentity_4 (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    vAdd v x⁻¹ = -vAdd v x := by
  rw [vAdd, vAdd, map_inv₀, WithZero.log_inv]

theorem vAddIdentity_18 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x / y) = vAdd v x - vAdd v y := by
  rw [div_eq_mul_inv, vAddIdentity_2 v hx (inv_ne_zero hy), vAddIdentity_4]
  ring

theorem vAddIdentity_3 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    vAdd v (x ^ n) = n * vAdd v x := by
  induction n with
  | zero => simp [vAdd]
  | succ n ih =>
    rw [pow_succ, vAddIdentity_2 v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem redIff_2 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = 1 ↔ vAdd v x = 0 := by
  rw [maximalIdealEqWithZero v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem valuationIffNumberField (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x ≤ 1 ↔ 0 ≤ vAdd v x := by
  rw [maximalIdealEqWithZero v hx, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

theorem valuationIffAsIdeal_4 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    1 < v.valuation K x ↔ vAdd v x < 0 := by
  rw [maximalIdealEqWithZero v hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos]

theorem vAddNonneg (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ vAdd v (n : K) := by
  rw [← valuationIffNumberField v (Nat.cast_ne_zero.mpr hn)]
  have := v.valuation_le_one (K := K) (n : 𝓞 K)
  simpa using this

theorem minLeVAdd_3 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x - y ≠ 0) : min (vAdd v x) (vAdd v y) ≤ vAdd v (x - y) := by
  have h := Valuation.map_sub (v.valuation K) x y
  rw [maximalIdealEqWithZero v hx, maximalIdealEqWithZero v hy, maximalIdealEqWithZero v hxy] at h
  rcases le_max_iff.mp h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega


theorem finitePlaceEqIdeal_5 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-vAdd v x) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', maximalIdealEqWithZero v hx,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, zpow_neg]
  push_cast
  rfl

theorem logPos_4 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem posLogEqMax_5 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    posLog (FinitePlace.mk v x) = max 0 (-(vAdd v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finitePlaceEqIdeal_5 v hx, Real.posLog, Real.log_zpow,
    max_mul_of_nonneg _ _ (logPos_4 v).le, zero_mul]
  push_cast
  rfl

theorem logEqVAdd_6 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    log (FinitePlace.mk v x) = -(vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finitePlaceEqIdeal_5 v hx, Real.log_zpow]
  push_cast
  ring

theorem finitePlaceEqOne_2 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0)
    (h : v.valuation K x = 1) : FinitePlace.mk v x = 1 := by
  rw [finitePlaceEqIdeal_5 v hx, (redIff_2 v hx).mp h, neg_zero, zpow_zero]

theorem finitePlaceEqHeightOneSpectrum (f : ℝ → ℝ) (hf : f 1 = 0) {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ᶠ w : FinitePlace K, f (w x) = ∑ v ∈ T, f (FinitePlace.mk v x) := by
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_eq_sum_of_support_subset _ fun v hvImpl => ?_
  by_contra h
  exact hvImpl (by
    change f (FinitePlace.mk v x) = 0
    rw [finitePlaceEqOne_2 v hx (by by_contra h'; exact h (hT v h')), hf])

theorem finitePlaceIdentity_15 {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∏ᶠ w : FinitePlace K, w x = ∏ v ∈ T, FinitePlace.mk v x := by
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hvImpl => ?_
  by_contra h
  exact hvImpl (by
    change FinitePlace.mk v x = 1
    exact finitePlaceEqOne_2 v hx (by by_contra h'; exact h (hT v h')))

theorem sumEqInfinitePlace_3 (f : ℝ → ℝ) (x : K) :
    ∑ σ : K →+* ℂ, f ‖σ x‖ = ∑ w : InfinitePlace K, (w.mult : ℝ) * f (w x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f (w x)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro σ hσ
  rw [← (Finset.mem_filter.mp hσ).2]
  rfl

theorem heightEqPosLog {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    Height.logHeight₁ x = ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(vAdd v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [NumberField.logHeight₁_eq, sumEqInfinitePlace_3,
    finitePlaceEqHeightOneSpectrum posLog Real.posLog_one hx T hT]
  congr 1
  exact Finset.sum_congr rfl fun v _ => posLogEqMax_5 v hx

theorem maxLeFinrank_2 {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, max 0 (vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      finrank ℚ K * ht x := by
  have hT' : ∀ v, v.valuation K x⁻¹ ≠ 1 → v ∈ T := fun v h =>
    hT v (by rwa [map_inv₀, ne_eq, inv_eq_one] at h)
  have h := heightEqPosLog (inv_ne_zero hx) T hT'
  rw [Height.logHeight₁_inv] at h
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', h]
  simp only [vAddIdentity_4, Int.cast_neg, neg_neg]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (σ : K →+* ℂ) _ =>
    Real.posLog_nonneg (x := ‖σ x⁻¹‖)]

theorem posLogEqFinrank {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(vAdd v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) =
      finrank ℚ K * ht x := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', heightEqPosLog hx T hT]

theorem vAddEqLog {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, (vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : K →+* ℂ, log ‖σ x‖ := by
  have h := prod_abs_eq_one (K := K) hx
  rw [finitePlaceIdentity_15 hx T hT] at h
  have hw : ∀ w : InfinitePlace K, 0 < w x := fun w => w.pos_iff.mpr hx
  have hm : ∀ v ∈ T, 0 < FinitePlace.mk v x := fun v _ => FinitePlace.pos_iff.mpr hx
  have h2 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw w) _).ne'
    (Finset.prod_pos hm).ne', Real.log_prod (fun w _ => (pow_pos (hw w) _).ne'),
    Real.log_prod (fun v hvImpl => (hm v hvImpl).ne')] at h2
  simp only [Real.log_pow] at h2
  rw [sumEqInfinitePlace_3]
  rw [Finset.sum_congr rfl fun v hvImpl => logEqVAdd_6 v hx] at h2
  simp only [neg_mul, Finset.sum_neg_distrib] at h2
  linarith


theorem heightOneSpectrumEqLog_3 (P : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred P]
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, P v → v ∈ T) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : P v), log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ T, if P v then log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T.filter P) fun {v} _ =>
    ⟨fun h => Finset.mem_filter.mpr ⟨hT v h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩,
    Finset.sum_filter]

theorem logBound_29 (n : ℕ) (hn : n ≠ 0) : ht (n : K) = log n := by
  have h := natAbsBound (F := K) (n : ℤ)
  push_cast at h
  rw [h, abs_of_nonneg (Nat.cast_nonneg _),
    max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)]

theorem vAddIdentity_24 (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p ≠ 0)
    (h : vAdd v (6 * p : K) = 0) : vAdd v (1728 : K) = 0 ∧ vAdd v (p : K) = 0 := by
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have e1 : (6 * p : K) ^ 6 = ((1728 : ℕ) : K) * ((27 * p ^ 6 : ℕ) : K) := by push_cast; ring
  have e2 : (6 * p : K) = ((6 : ℕ) : K) * (p : K) := by push_cast; ring
  have h6Impl : (6 * p : K) ≠ 0 := mul_ne_zero (by norm_num) hp'
  have h1 := vAddIdentity_3 v h6Impl 6
  rw [e1, vAddIdentity_2 v (by norm_num) (Nat.cast_ne_zero.mpr (by positivity)), h] at h1
  have h2 := vAddIdentity_2 v (K := K) (x := ((6 : ℕ) : K)) (y := (p : K)) (by norm_num) hp'
  rw [← e2, h] at h2
  have a := vAddNonneg v (K := K) (n := 1728) (by norm_num)
  have b := vAddNonneg v (K := K) (n := 27 * p ^ 6) (by positivity)
  have c := vAddNonneg v (K := K) (n := 6) (by norm_num)
  have d := vAddNonneg v (K := K) (n := p) hp
  push_cast at a b c d h1 h2
  constructor <;> omega

end FiniteDimensionalSubalgebraCondition

section ComputableFactorialCondition

variable {K : Type} [Field K] [NumberField K]

theorem logBound_660 {a b : ℝ} {p : ℕ} (hp : p ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ (p : ℝ) ^ 300 * max 1 b ^ 3) : log a ≤ 300 * log p + 3 * posLog b := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hm : (0 : ℝ) < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← Real.posLog_eq_log_max_one hb] at h1
  push_cast at h1
  linarith

theorem addBound_532 (k a b n y : ℤ) (hk : k = 2 ∨ k = 10) (t s c : ℤ)
    (ht : t = 3 * a - n) (hs : s = 2 * b - n) (hc : c = 24 * y - 2 * k * n) (ht0Impl : 0 ≤ t)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hpos : t ≠ 0 ∨ s ≠ 0)
    (h10Impl : k = 10 → 3 ∣ n) : 24 ≤ 8 * t + 12 * s + c := by
  rcases hk with rfl | rfl
  · omega
  · have := h10Impl rfl
    omega

theorem logLeFinrank_4 (c₄ c₆ D y J : K) (k p : ℕ) (hp : p.Prime) (hk : k = 2 ∨ k = 10)
    (hD : D ≠ 0) (hc₄ : c₄ ≠ 0) (hValueNeZero_19 : c₆ ≠ 0) (hy : y ≠ 0) (hJImpl : J = c₄ ^ 3 / D)
    (hJ1 : J - 1728 = c₆ ^ 2 / D)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K),
      3 * min 0 (vAdd w J) - 144 * vAdd w (p : K) ≤ vAdd w (y ^ 24 / D ^ (2 * k)))
    (hExpBound_8 : ∀ σ : K →+* ℂ, ‖σ (y ^ 24 / D ^ (2 * k))‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ J‖ ^ 3)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∈ S, vAdd w (6 * p : K) = 0 ∧ 0 ≤ vAdd w J ∧
      (vAdd w J ≠ 0 ∨ vAdd w (J - 1728) ≠ 0) ∧ (k = 10 → (3 : ℤ) ∣ vAdd w D)) :
    24 * ∑ w ∈ S, log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank ℚ K * (23 * ht J + 12 * (log 1728 + log 2) + 444 * log p) := by
  classical
  have hJ0Impl : J ≠ 0 := by rw [hJImpl]; exact div_ne_zero (pow_ne_zero 3 hc₄) hD
  have hValueNeZero_34 : J - 1728 ≠ 0 := by rw [hJ1]; exact div_ne_zero (pow_ne_zero 2 hValueNeZero_19) hD
  have hz : y ^ 24 / D ^ (2 * k) ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hD)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1728 : (1728 : K) ≠ 0 := by norm_num
  set z := y ^ 24 / D ^ (2 * k) with ratFunc_83
  set T := S ∪ heightOneSpectrum z ∪ heightOneSpectrum J ∪ heightOneSpectrum (J - 1728) ∪
    heightOneSpectrum (p : K) with hT
  have yMemT : ∀ w, (w ∈ S ∨ vAdd w z ≠ 0 ∨ vAdd w J ≠ 0 ∨ vAdd w (J - 1728) ≠ 0 ∨
      vAdd w (p : K) ≠ 0) → w ∈ T := by
    intro w h
    simp only [hT, Finset.mem_union, valuationIff_6 hz, valuationIff_6 hJ0Impl,
      valuationIff_6 hValueNeZero_34, valuationIff_6 hp0, ne_eq, redIff_2 w hz,
      redIff_2 w hJ0Impl, redIff_2 w hValueNeZero_34, redIff_2 w hp0]
    tauto
  set l : HeightOneSpectrum (𝓞 K) → ℝ := fun w => log (Ideal.absNorm w.asIdeal : ℝ) with hl
  have hAlgebraMapNeZero : ∀ w, 0 ≤ l w := fun w => (logPos_4 w).le
  have key : ∀ w ∈ T, 24 * (if w ∈ S then l w else 0) ≤
      8 * (max 0 (vAdd w J : ℝ) * l w) + 12 * (max 0 (vAdd w (J - 1728) : ℝ) * l w) +
      (vAdd w z : ℝ) * l w + 3 * (max 0 (-(vAdd w J : ℝ)) * l w) +
      144 * ((vAdd w (p : K) : ℝ) * l w) := by
    intro w _
    have hl' := hAlgebraMapNeZero w
    have hf := hfin w
    have hpn := vAddNonneg w (K := K) hp.ne_zero
    have hminImpl : (3 * min 0 (vAdd w J) : ℤ) = -3 * max 0 (-vAdd w J) := by
      rcases le_total 0 (vAdd w J) with h | h
      · rw [min_eq_left h, max_eq_left (by omega)]; ring
      · rw [min_eq_right h, max_eq_right (by omega)]; ring
    have hbase : (0 : ℝ) ≤ (vAdd w z : ℝ) + 3 * max 0 (-(vAdd w J : ℝ)) +
        144 * (vAdd w (p : K) : ℝ) := by
      have : (0 : ℤ) ≤ vAdd w z + 3 * max 0 (-vAdd w J) + 144 * vAdd w (p : K) := by
        rw [hminImpl] at hf; omega
      exact_mod_cast this
    have m1 : (0 : ℝ) ≤ max 0 (vAdd w J : ℝ) := le_max_left _ _
    have prodEqMul : (0 : ℝ) ≤ max 0 (vAdd w (J - 1728) : ℝ) := le_max_left _ _
    split_ifs with hw
    · obtain ⟨h6Impl, hj0, hNeInProof, h10Impl⟩ := hS w hw
      obtain ⟨hVariableChangeA_4, op⟩ := vAddIdentity_24 w hp.ne_zero h6Impl
      have hs := minLeVAdd_3 w hJ0Impl h1728 hValueNeZero_34
      rw [hVariableChangeA_4] at hs
      have resInProof_5 : vAdd w J = 3 * vAdd w c₄ - vAdd w D := by
        rw [hJImpl, vAddIdentity_18 w (pow_ne_zero 3 hc₄) hD, vAddIdentity_3 w hc₄]; push_cast; ring
      have hVAddIdentity_10 : vAdd w (J - 1728) = 2 * vAdd w c₆ - vAdd w D := by
        rw [hJ1, vAddIdentity_18 w (pow_ne_zero 2 hValueNeZero_19) hD, vAddIdentity_3 w hValueNeZero_19]; push_cast; ring
      have aevalMembership : vAdd w z = 24 * vAdd w y - 2 * (k : ℤ) * vAdd w D := by
        rw [ratFunc_83, vAddIdentity_18 w (pow_ne_zero _ hy) (pow_ne_zero _ hD), vAddIdentity_3 w hy,
          vAddIdentity_3 w hD]
        push_cast; ring
      have hz0Impl : 0 ≤ vAdd w z := by
        rw [op, min_eq_left hj0] at hf; omega
      have hs0 : 0 ≤ vAdd w (J - 1728) := le_trans (le_min hj0 le_rfl) hs
      have g := addBound_532 (k : ℤ) (vAdd w c₄) (vAdd w c₆) (vAdd w D) (vAdd w y)
        (by rcases hk with h | h <;> simp [h]) (vAdd w J) (vAdd w (J - 1728)) (vAdd w z)
        resInProof_5 hVAddIdentity_10 aevalMembership hj0 hs0 hz0Impl hNeInProof (fun h => h10Impl (by exact_mod_cast h))
      have grImpl : (24 : ℝ) ≤ 8 * (vAdd w J : ℝ) + 12 * (vAdd w (J - 1728) : ℝ) +
          (vAdd w z : ℝ) := by exact_mod_cast g
      have e1 : max 0 (vAdd w J : ℝ) = vAdd w J := max_eq_right (by exact_mod_cast hj0)
      have e2 : max 0 (vAdd w (J - 1728) : ℝ) = vAdd w (J - 1728) :=
        max_eq_right (by exact_mod_cast hs0)
      have e4 : max 0 (-(vAdd w J : ℝ)) = 0 :=
        max_eq_left (by have : (0 : ℝ) ≤ vAdd w J := by exact_mod_cast hj0
                        linarith)
      have e5 : (vAdd w (p : K) : ℝ) = 0 := by exact_mod_cast op
      rw [e1, e2, e4, e5]
      nlinarith [mul_le_mul_of_nonneg_right grImpl hl']
    · nlinarith [mul_nonneg hbase hl', mul_nonneg m1 hl', mul_nonneg prodEqMul hl']
  have hsum := Finset.sum_le_sum key
  have hST : S ⊆ T := fun w hw => yMemT w (Or.inl hw)
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hInrIdentity_4 := maxLeFinrank_2 hJ0Impl T fun w h => yMemT w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, redIff_2 w hJ0Impl] at h))))
  have hInrIdentity_41 := maxLeFinrank_2 hValueNeZero_34 T fun w h => yMemT w (Or.inr (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, redIff_2 w hValueNeZero_34] at h)))))
  have placeValuationIdentity := posLogEqFinrank hJ0Impl T fun w h => yMemT w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, redIff_2 w hJ0Impl] at h))))
  have sZ := vAddEqLog hz T fun w h => yMemT w (Or.inr (Or.inl
    (by rwa [ne_eq, redIff_2 w hz] at h)))
  have sp := vAddEqLog hp0 T fun w h => yMemT w (Or.inr (Or.inr (Or.inr (Or.inr
    (by rwa [ne_eq, redIff_2 w hp0] at h)))))
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have hEqInProof_40 : ∑ σ : K →+* ℂ, log ‖σ (p : K)‖ = finrank ℚ K * log p := by
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have hLogBound_113 : ∑ σ : K →+* ℂ, log ‖σ z‖ ≤
      finrank ℚ K * (300 * log p) + 3 * ∑ σ : K →+* ℂ, posLog ‖σ J‖ := by
    have := Finset.sum_le_sum fun (σ : K →+* ℂ) (_ : σ ∈ Finset.univ) =>
      logBound_660 hp.ne_zero (norm_pos_iff.mpr ((map_ne_zero σ).mpr hz)) (norm_nonneg _)
        (hExpBound_8 σ)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard] at this
    linarith
  have hsub := subLeLog J (1728 : K)
  have hLogIdentity_190 : ht (1728 : K) = log 1728 := by
    have := logBound_29 (K := K) 1728 (by norm_num); push_cast at this; exact this
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hsubImpl : finrank ℚ K * ht (J - 1728) ≤ finrank ℚ K * (ht J + log 1728 + log 2) := by
    rw [hLogIdentity_190] at hsub; exact mul_le_mul_of_nonneg_left hsub hd.le
  nlinarith [hsum, hInrIdentity_4, hInrIdentity_41, placeValuationIdentity, sZ, sp, hEqInProof_40, hLogBound_113, hsubImpl]

end ComputableFactorialCondition

section UniformEffectiveAlgebra

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Polynomial in
theorem differentIdealMembership {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L] :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  set z : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hp⟩
  have hIntermediateFieldMembership : algebraMap (𝓞 L) L z = IsCyclotomicExtension.zeta p F L := rfl
  have hPowEqPolynomial_2 : z ^ p = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, hIntermediateFieldMembership, map_one]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 F) z := IsIntegralClosure.isIntegral (𝓞 F) L z
  have hdvd : minpoly (𝓞 F) z ∣ X ^ p - 1 :=
    minpoly.isIntegrallyClosed_dvd hint (by simp [hPowEqPolynomial_2])
  obtain ⟨g, hg⟩ := hdvd
  have hmem : aeval z (derivative (minpoly (𝓞 F) z)) ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 F) F L z
      (by rw [hIntermediateFieldMembership]; exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have hderImpl := congrArg (fun q => aeval z (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at hderImpl
  have h1 : (p : 𝓞 L) * z ^ (p - 1) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have : aeval z (C (p : 𝓞 F) * X ^ (p - 1)) = (p : 𝓞 L) * z ^ (p - 1) := by simp
    rw [← this, map_mul, hderImpl]
    exact Ideal.mul_mem_right _ _ hmem
  have h2 : (p : 𝓞 L) = (p : 𝓞 L) * z ^ (p - 1) * z := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, hPowEqPolynomial_2, mul_one]
  rw [h2]
  exact Ideal.mul_mem_right _ _ h1

open Polynomial in
theorem ramificationIdxEqOne_3 {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} F L] (v : HeightOneSpectrum (𝓞 F)) (hvImpl : (p : 𝓞 F) ∉ v.asIdeal)
    {P : Ideal (𝓞 L)} (hP : P ∈ v.asIdeal.primesOver (𝓞 L)) : P.ramificationIdx (𝓞 F) = 1 := by
  have : P.IsPrime := hP.1
  have : P.LiesOver v.asIdeal := hP.2
  have hpos := Ideal.ramificationIdx_pos P (𝓞 F)
  have hRamificationIdxEqBy : P ^ P.ramificationIdx (𝓞 F) ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hP)
  by_contra hNeInProof
  have h2 : 1 ≤ P.ramificationIdx (𝓞 F) - 1 := by omega
  have hd := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F L P hpos.ne' v.ne_bot hRamificationIdxEqBy
  have hle : differentIdeal (𝓞 F) (𝓞 L) ≤ P :=
    Ideal.le_of_dvd ((pow_one P ▸ pow_dvd_pow P h2).trans hd)
  have hpP : (p : 𝓞 L) ∈ P := hle differentIdealMembership
  apply hvImpl
  rw [Ideal.mem_of_liesOver P v.asIdeal]
  simpa using hpP

theorem logEqFinrank_2 {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L]
    (v : HeightOneSpectrum (𝓞 F)) (hvImpl : v.valuation F (p : F) = 1) :
    ∑ w ∈ heightOneSpectrum_11 L {v}, Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hv' : (p : 𝓞 F) ∉ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_eq_one_iff,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
    simpa using hvImpl
  have hmapImpl : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) = ∏ w ∈ heightOneSpectrum_11 L {v}, w.asIdeal := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    symm
    apply Finset.prod_nbij (fun w => w.asIdeal)
    · intro w hw
      obtain ⟨v', hv'', h⟩ := asIdealIff_5.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      have hw' : w.asIdeal ∈ v'.asIdeal.primesOver (𝓞 L) := ⟨w.isPrime, ⟨h.symm⟩⟩
      exact Set.mem_toFinset.mpr hw'
    · intro a _ b _ h
      exact HeightOneSpectrum.ext h
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      refine ⟨⟨P, hP'.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'⟩, ?_, rfl⟩
      exact asIdealIff_5.mpr ⟨v, Finset.mem_singleton_self v, hP'.2.over.symm⟩
    · intro w hw
      obtain ⟨v', hv'', h⟩ := asIdealIff_5.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      rw [ramificationIdxEqOne_3 v' hv' ⟨w.isPrime, ⟨h.symm⟩⟩, pow_one]
  have hnorm : Ideal.absNorm v.asIdeal ^ finrank F L =
      ∏ w ∈ heightOneSpectrum_11 L {v}, Ideal.absNorm w.asIdeal := by
    rw [← map_prod, ← hmapImpl, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hpos : ∀ w ∈ heightOneSpectrum_11 L {v}, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have hIdealIdentity_12 : (Ideal.absNorm v.asIdeal : ℝ) ^ finrank F L =
      ∏ w ∈ heightOneSpectrum_11 L {v}, (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast hnorm
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow, hIdealIdentity_12]


theorem corollariesEqAssociates (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) {x : F} (hx : x ≠ 0) :
    vAdd w (algebraMap F L x) = (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * vAdd v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have e := HeightOneSpectrum.valuation_liesOver L v w x
  rw [maximalIdealEqWithZero v hx, maximalIdealEqWithZero w ((map_ne_zero _).mpr hx), ← WithZero.exp_nsmul,
    WithZero.exp_inj, nsmul_eq_mul] at e
  linarith

omit [NumberField F] in
theorem asIdealNeZero (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot

omit [NumberField F] in
theorem sumIdentity_325 (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f : HeightOneSpectrum (𝓞 L) → ℝ) :
    ∑ w ∈ heightOneSpectrum_11 L S, f w = ∑ v ∈ S, ∑ w ∈ heightOneSpectrum_11 L {v}, f w := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, asIdealIff_5, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hvImpl, h⟩; exact ⟨v, hvImpl, v, rfl, h⟩
    · rintro ⟨v, hvImpl, v', rfl, h⟩; exact ⟨v', hvImpl, h⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro w ha hb
    simp only [asIdealIff_5, Finset.mem_singleton, exists_eq_left] at ha hb
    exact hab (HeightOneSpectrum.ext (ha.symm.trans hb))

end UniformEffectiveAlgebra

end Corollaries.PowSubOneDvdDifferentIdealAuxMapTheory
