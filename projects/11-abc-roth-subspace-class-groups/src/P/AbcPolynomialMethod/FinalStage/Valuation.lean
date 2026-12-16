import P.AbcPolynomialMethod.FinalStage.NumberFieldIsGaloisCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers
open NumberField IsDedekindDomain

namespace MapRingEquivApplyMapRingHomApplyTheory

section primeAlgebraicNumbers
variable {L : Type} [Field L] [NumberField L]

theorem valuationLeOne_3 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (n : ℕ) : w.valuation L (n : L) ≤
    1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem valuationIffAsIdeal (w : SharpInequalityReduction.heightOneSpectrum_3 L) (n : ℕ) : w.valuation L (n : L) <
    1 ↔
    (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem asIdealNotMem_2 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q m : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) (hm :
    Nat.Coprime q m) :
    (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) *
      ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem existsHeightOneSpectrumAsIdeal {q : ℕ} (hq : q.Prime) : ∃ w : SharpInequalityReduction.heightOneSpectrum_3 L, SharpInequalityReduction.AlgebraMapDefsCondition w
    q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
      (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))
                           (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem valuationIdentityPos {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) : 0 <
    SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (valuationIffAsIdeal w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [SharpInequalityReduction.sInfMatrixGt]
  linarith

theorem valuationIdentityEqZero_12 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {y : L} (h : w.valuation L y = 1) :
    SharpInequalityReduction.sInfMatrixGt w y = 0 := by
  simp [SharpInequalityReduction.sInfMatrixGt, h]

theorem vAddIffValuation {w : SharpInequalityReduction.heightOneSpectrum_3 L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤
    SharpInequalityReduction.sInfMatrixGt w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [SharpInequalityReduction.sInfMatrixGt, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [SharpInequalityReduction.sInfMatrixGt]
  linarith

theorem oneLtValuation_3 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {y : L} (h : SharpInequalityReduction.sInfMatrixGt w y < 0) :
    1 < w.valuation L y := by
  by_contra h'
  exact absurd (vAddIffValuation (not_lt.1 h')) (not_le.2 h)

theorem valueNonneg_144 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} {y : L} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) (h :
    w.valuation L y ≤ 1) : 0 ≤
    SharpInequalityReduction.clsInProof_2 w q y :=
  div_nonneg (by exact_mod_cast vAddIffValuation h) (by exact_mod_cast (valuationIdentityPos hw).le)

theorem valuationNeOne {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} {y : L} (h :
    SharpInequalityReduction.clsInProof_2 w q y ≠ 0) :
    w.valuation L y ≠ 1 := by
  intro h1
  simp [SharpInequalityReduction.clsInProof_2, valuationIdentityEqZero_12 h1] at h

theorem neBotOfGtLog {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) :
        False := by
  have hb0Impl : b ≠ 0 := ne_bot_of_gt hab
  have differentiableOnEqExp : b.log ≤ 0 := by
    rw [← WithZero.exp_log hb0Impl, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log hb0Impl, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log hb0Impl, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega

variable (g : L ≃ₐ[ℚ] L)

def heightOneSpectrumComap (w : SharpInequalityReduction.heightOneSpectrum_3 L) : SharpInequalityReduction.heightOneSpectrum_3 L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem intValuationIdentity (w : SharpInequalityReduction.heightOneSpectrum_3 L) (r : 𝓞 L) :
    (heightOneSpectrumComap g w).intValuation r = w.intValuation
        (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (heightOneSpectrumComap g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (heightOneSpectrumComap g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (heightOneSpectrumComap g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((heightOneSpectrumComap g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (neBotOfGtLog (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (neBotOfGtLog ((heightOneSpectrumComap g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem valuationIdentity_34 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) : (heightOneSpectrumComap g w).valuation L y =
    w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuationIdentity, intValuationIdentity]

theorem valuationIdentityIdentity_60 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) : SharpInequalityReduction.sInfMatrixGt (heightOneSpectrumComap g w) y
    = SharpInequalityReduction.sInfMatrixGt w (g y) := by
  simp [SharpInequalityReduction.sInfMatrixGt, valuationIdentity_34]

theorem adicAbvEq (w : SharpInequalityReduction.heightOneSpectrum_3 L) (q : ℕ) (y : L) : SharpInequalityReduction.clsInProof_2
    (heightOneSpectrumComap g w) q y = SharpInequalityReduction.clsInProof_2 w q (g y) := by
  simp [SharpInequalityReduction.clsInProof_2, valuationIdentityIdentity_60]

theorem overInProof_5 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) :
    SharpInequalityReduction.AlgebraMapDefsCondition (heightOneSpectrumComap g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← valuationIffAsIdeal, valuationIdentity_34, map_natCast]
  exact (valuationIffAsIdeal w q).2 hw.2

section BelowInProof
variable {F : Type} [Field F] [NumberField F]

theorem asIdealIdentity (τ : F →ₐ[ℚ] L) {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition
    w q) :
    ∃ P : SharpInequalityReduction.heightOneSpectrum_3 F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have hNeInProof : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : SharpInequalityReduction.heightOneSpectrum_3 F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, hNeInProof⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)

theorem redIff_2 {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem valuationIff_13 {P : SharpInequalityReduction.heightOneSpectrum_3 F} {w : SharpInequalityReduction.heightOneSpectrum_3 L} {τ
    : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [redIff_2 _ hy, redIff_2 _
    ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP, map_inv₀]

theorem finrankLeCard_4 [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤
    Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective

def equivPerm_14 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp

theorem equivPermIdentity_4 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (equivPerm_14 σ γ i) y := by
  simp [equivPerm_14]

end BelowInProof

theorem valuationEqOne_89 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem inlInrDivPowEq {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw :
    SharpInequalityReduction.AlgebraMapDefsCondition w q) (hγ : SharpInequalityReduction.ExplicitBoundsDimConditionCondition_2 w γ)
    (hN : Nat.Coprime q N) (inlInr : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have hValueNonneg_2 : ζ ≠ 0 := by
    rintro rfl
    simp [inlInr] at hζ
  by_contra hNeInProof
  set δ := γ ζ / ζ with hδ
  have hPowBound_86 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => hNeInProof ((div_eq_one_iff_eq hValueNonneg_2).1 h)
  have hValuationEqBy_23 : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, valuationEqOne_89 inlInr hζ, div_one]
    exact hγ ζ (valuationEqOne_89 inlInr hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, hPowBound_86]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) hValuationEqBy_23
    rw [valuationEqOne_89 inlInr (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, hPowBound_86, one_pow])]
  exact asIdealNotMem_2 hw hN ((valuationIffAsIdeal w N).1 hlt)

def nNReal (w : SharpInequalityReduction.heightOneSpectrum_3 L) (q : ℕ) : NNReal := ⟨Real.exp (1 / SharpInequalityReduction.sInfMatrixGt w
    (q : L)), (Real.exp_pos _).le⟩

theorem oneLtNNReal_2 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) : 1 <
    nNReal w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / SharpInequalityReduction.sInfMatrixGt w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm
      (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast valuationIdentityPos hw)))

theorem logIdentity_72 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) {y : L}
    (hy : y ≠ 0) :
    -Real.log (w.adicAbv (oneLtNNReal_2 hw) y) = SharpInequalityReduction.clsInProof_2 w q y := by
  have hvImpl : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (oneLtNNReal_2 hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ hvImpl, NNReal.coe_zpow]
  have h1 : (WithZero.unzero hvImpl).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero hvImpl]
    rfl
  rw [h1, Real.log_zpow, show ((nNReal w q : NNReal) : ℝ) = Real.exp (1 / SharpInequalityReduction.sInfMatrixGt w (q
      : L)) from rfl,
      Real.log_exp]
  simp only [SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.sInfMatrixGt]
  push_cast
  ring

theorem maxBound_17 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) (z : L) :
    max (SharpInequalityReduction.clsInProof_2 w q z) 0 + SharpInequalityReduction.clsInProof_2 w q (1 - z) ≤
        SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) z := by
  unfold SharpInequalityReduction.maxInProof_10
  rcases le_or_gt 0 (SharpInequalityReduction.clsInProof_2 w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -SharpInequalityReduction.clsInProof_2 w q z ≤ 0)]
    linarith [le_max_left (SharpInequalityReduction.clsInProof_2 w q (1 - z)) 0]
  have hordImpl : SharpInequalityReduction.sInfMatrixGt w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc)
        (by exact_mod_cast (valuationIdentityPos hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact oneLtValuation_3 hordImpl)
  have h2 : SharpInequalityReduction.clsInProof_2 w q (1 - z) = SharpInequalityReduction.clsInProof_2 w q z :=
      by simp [SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.sInfMatrixGt, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -SharpInequalityReduction.clsInProof_2 w q z)]
  linarith

theorem maxBound_13 (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤
        SharpInequalityReduction.maxInProof_10 (fun y => -Real.log ‖φ y‖) z := by
  unfold SharpInequalityReduction.maxInProof_10
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have hl2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) :=
          Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 =
      max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def primesInProof_7 (y : L) : Set Nat.Primes := {q | ∃ w : SharpInequalityReduction.heightOneSpectrum_3 L, SharpInequalityReduction.AlgebraMapDefsCondition w q
    ∧ w.valuation L y ≠ 1}

theorem primesInProof_9 {y : L} (hy : y ≠ 0) : (primesInProof_7 y).Finite := by
  have hsub : primesInProof_7 y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support
      (𝓞 L) y⁻¹, {q : Nat.Primes | SharpInequalityReduction.AlgebraMapDefsCondition w q} := by
    rintro q ⟨w, hw, hvImpl⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne hvImpl with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra hNeInProof
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => hNeInProof (Subtype.ext h)
  exact asIdealNotMem_2 hq hc hq'.2

theorem valueEqZero_161 {y : L} {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : Nat.Primes} (hw :
    SharpInequalityReduction.AlgebraMapDefsCondition w q)
    (hq : q ∉ primesInProof_7 y) :
    SharpInequalityReduction.clsInProof_2 w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, valuationNeOne h⟩

def valuationInProof_14 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem valuationNonneg (w : SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) (e : ℕ) : 0 ≤ valuationInProof_14 w y e := by
  unfold valuationInProof_14
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem valuationLeOne_21 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : SharpInequalityReduction.heightOneSpectrum_3 L) (H : Fin s
    → SharpInequalityReduction.PermEquivPermData d) :
    SharpInequalityReduction.valuationInProof_6 ζ x w H ≤ 1 := by
  unfold SharpInequalityReduction.valuationInProof_6
  split_ifs <;> norm_num

omit [NumberField L] in
theorem valueNeZero_81 {d s : ℕ} {ζ : L} {x : Fin d → L} {grImpl : Fin d → Fin s → L}
    {H : Fin s → SharpInequalityReduction.PermEquivPermData d}
    (hJImpl : SharpInequalityReduction.matrixDependent ζ x grImpl H ≠ 0) (a : Fin s) : (H a).algebraMapIdentity ζ x ≠ 0 := by
  intro h
  apply hJImpl
  unfold SharpInequalityReduction.matrixDependent
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end primeAlgebraicNumbers

theorem finitePlaceLeLog (adicAbvInProof : SharpInequalityReduction.NumberFieldIsGaloisCondition_17) (hFI : PadicValRatPadicValNatTheory.NumberFieldIsGaloisCondition_25)
    (hIP : SharpInequalityReduction.NumberFieldIsGaloisCondition_7) (hLogBound_47 : SharpInequalityReduction.NumberFieldIsGaloisCondition_21)
    (locInProof_62 : SharpInequalityReduction.NumberFieldAbsoluteValueCondition_4) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (grImpl : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : SharpInequalityReduction.FilterCondition ζ (fun i => σ i x₀) grImpl) (hdetImpl : (Matrix.of fun a => grImpl (A a)).det ≠ 0)
    (hDLeCard : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hW : SharpInequalityReduction.AlgebraMapDefsCondition
        W q) (P : Fin d → SharpInequalityReduction.heightOneSpectrum_3 F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → SharpInequalityReduction.PermEquivPermData d, (SharpInequalityReduction.matrixDependent ζ
        (fun i => σ i x₀) grImpl H ≠ 0 ∧ (∀ a, (H a).ShiftCondition) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, SharpInequalityReduction.SubgroupZpowersCondition W γ ∧ SharpInequalityReduction.SubmoduleCondition_5 ζ
          (fun i => σ i x₀) γ π ∧ ∀ a,
      (H a).perm = π)) ∧ ∑ a, (SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 W q) (σ (A a) x₀) -
          valuationInProof_14 W (σ (A a) x₀)
          (SharpInequalityReduction.sInfMatrixGt (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + SharpInequalityReduction.clsInProof_2 W q
            (d.factorial : L)) + 1 else 0) -
        SharpInequalityReduction.clsInProof_2 W q (Matrix.of fun a => grImpl (A a)).det ≤
      -SharpInequalityReduction.clsInProof_2 W q (SharpInequalityReduction.matrixDependent ζ
          (fun i => σ i x₀) grImpl H) - SharpInequalityReduction.valuationInProof_6 ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, hJImpl, hineq⟩ := locInProof_62 L ζ (fun i => σ i x₀) grImpl A
        (W.adicAbv (oneLtNNReal_2 hW)) hgen.ne hdetImpl
    refine ⟨H, ⟨hJImpl, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have algebraMapInProof_149 : ∑ a, SharpInequalityReduction.maxInProof_10
        (fun y => -Real.log (W.adicAbv (oneLtNNReal_2 hW) y)) (σ (A a) x₀) =
        ∑ a, SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 W q) (σ (A a) x₀) := Finset.sum_congr
            rfl fun a _ => by
      unfold SharpInequalityReduction.maxInProof_10
      dsimp only
      rw [logIdentity_72 hW (hgen.ne _).1, logIdentity_72 hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (oneLtNNReal_2 hW) ((d.factorial : ℕ) : L)) =
        -SharpInequalityReduction.clsInProof_2 W q (d.factorial : L) := by
      rw [← logIdentity_72 hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (oneLtNNReal_2 hW) (Matrix.of fun a => grImpl (A a)).det) =
        SharpInequalityReduction.clsInProof_2 W q (Matrix.of fun a => grImpl (A a)).det := logIdentity_72 hW hdetImpl
    have hJ' : Real.log (W.adicAbv (oneLtNNReal_2 hW) (SharpInequalityReduction.matrixDependent ζ
        (fun i => σ i x₀) grImpl H)) =
        -SharpInequalityReduction.clsInProof_2 W q (SharpInequalityReduction.matrixDependent ζ (fun i => σ i x₀) grImpl H) := by
      rw [← logIdentity_72 hW hJImpl]
      ring
    rw [algebraMapInProof_149, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 W q) (σ (A a) x₀) - valuationInProof_14 W (σ
        (A a) x₀)
        (SharpInequalityReduction.sInfMatrixGt (P (A a)) (q : F)).toNat) ≤ ∑ a, SharpInequalityReduction.maxInProof_10
            (SharpInequalityReduction.clsInProof_2 W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [valuationNonneg W (σ (A a) x₀)
                                        (SharpInequalityReduction.sInfMatrixGt (P (A a)) (q : F)).toNat]
    linarith [valuationLeOne_21 ζ (fun i => σ i x₀) W H]
  · have hGLeMul_2 : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := adicAbvInProof L W q hW hGLeMul_2
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have hEquivPermIdentity_6 : SharpInequalityReduction.SubmoduleCondition_5 ζ (fun i => σ i x₀) γ (equivPerm_14 σ γ) :=
      ⟨inlInrDivPowEq hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i =>
          equivPermIdentity_4 σ γ i x₀⟩
    have realInProof_31 : ∀ i, SharpInequalityReduction.AlgebraMapDefsCondition (P i) q := fun i =>
        ⟨hW.1, (valuationIffAsIdeal (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (valuationIffAsIdeal W q).2 hW.2))⟩
    have he : ∀ i, 0 < (SharpInequalityReduction.sInfMatrixGt (P i) (q : F)).toNat ∧ (γ ^ (SharpInequalityReduction.sInfMatrixGt (P i)
        (q : F)).toNat) (σ i x₀) =
        σ i x₀ := fun i =>
      ⟨by have := valuationIdentityPos (realInProof_31 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, hJImpl, hineq⟩ := hLogBound_47 hFI L ζ (fun i => σ i x₀) grImpl A W q γ (equivPerm_14 σ γ)
      (fun i => (SharpInequalityReduction.sInfMatrixGt (P i) (q : F)).toNat) hgen hW
          (lt_of_le_of_lt hDLeCard hGLeMul_2) hγ hEquivPermIdentity_6 he hdetImpl
    refine ⟨H, ⟨hJImpl, fun a => (hH a).2, fun h => absurd h hq, fun _ =>
        ⟨γ, equivPerm_14 σ γ, hγ, hEquivPermIdentity_6, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, valuationInProof_14]
    linarith

theorem matrixDependentLeLog (locInProof_62 : SharpInequalityReduction.NumberFieldAbsoluteValueCondition_4) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ :
    L)
    (x : Fin d → L)
    (grImpl : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (hdetImpl : (Matrix.of fun a => grImpl (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → SharpInequalityReduction.PermEquivPermData d, (SharpInequalityReduction.matrixDependent ζ x grImpl H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H
        a).ShiftCondition) ∧
      ∑ a, SharpInequalityReduction.maxInProof_10 (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
        (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => grImpl (A a)).det‖ ≤
            Real.log ‖φ (SharpInequalityReduction.matrixDependent ζ x grImpl H)‖ := by
  obtain ⟨H, hH, hJImpl, hineq⟩ := locInProof_62 L ζ x grImpl A (NumberField.place φ) hx hdetImpl
  refine ⟨H, ⟨hJImpl, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end MapRingEquivApplyMapRingHomApplyTheory
end ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers
