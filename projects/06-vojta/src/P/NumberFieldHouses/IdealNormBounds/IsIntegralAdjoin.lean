import P.NumberFieldHouses.EffectiveCurveHeights.MapRingHomIrreducible
import P.NumberFieldHouses.IdealNormBounds.FinrankFinrankPos2
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos
import P.NumberFieldHouses.IdealNormBounds.UnfoldFinrank
import P.NumberFieldHouses.IdealNormBounds.EvalIdentity

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Module IsDedekindDomain

namespace RedData
variable {F : Type} [Field F] [NumberField F]

def isIntegralAdjoin_3 (v : HeightOneSpectrum (𝓞 F)) (t : F) : ℕ := (WithZero.log (v.valuation F t)).toNat

theorem valuationLeWithZero_2 (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    v.valuation F t ≤ WithZero.exp ((isIntegralAdjoin_3 v t : ℕ) : ℤ) :=
  WithZero.le_exp_of_log_le (Int.self_le_toNat _)

theorem yMemAsIdeal {v : HeightOneSpectrum (𝓞 F)} {t : F} (ht : t ≠ 0) {y : 𝓞 F}
    (hy : v.valuation F (t * y) ≤ 1) : y ∈ v.asIdeal ^ isIntegralAdjoin_3 v t := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
  have h0 : v.valuation F t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have hexpImpl : v.valuation F t = WithZero.exp (WithZero.log (v.valuation F t)) := (WithZero.exp_log h0).symm
  rw [map_mul, hexpImpl] at hy
  unfold isIntegralAdjoin_3
  generalize WithZero.log (v.valuation F t) = k at hy
  rcases le_or_gt k 0 with hk0Impl | hk0Impl
  · rw [Int.toNat_of_nonpos hk0Impl]
    simpa using HeightOneSpectrum.valuation_le_one (K := F) v y
  · rw [Int.toNat_of_nonneg hk0Impl.le]
    calc v.valuation F (y : F) = WithZero.exp (-k) * (WithZero.exp k * v.valuation F (y : F)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-k) * 1 := mul_le_mul' le_rfl hy
      _ = _ := mul_one _

theorem powIdentity_282 {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ v ∉ S, v.valuation F t ≤ 1) {y : 𝓞 F}
    (hy : y ∈ ∏ v ∈ S, v.asIdeal ^ ((isIntegralAdjoin_3 v t + m - 1) / m)) :
    ∃ x : 𝓞 F, (x : F) = t * (y : F) ^ m := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (t * (y : F) ^ m)
    fun v => by
      rw [map_mul, map_pow]
      by_cases hvImpl : v ∈ S
      · have hle : (∏ v ∈ S, v.asIdeal ^ ((isIntegralAdjoin_3 v t + m - 1) / m)) ≤
            v.asIdeal ^ ((isIntegralAdjoin_3 v t + m - 1) / m) :=
          Ideal.prod_le_inf.trans (Finset.inf_le (f := fun v => v.asIdeal ^ ((isIntegralAdjoin_3 v t + m - 1) / m)) hvImpl)
        have hyv : y ∈ v.asIdeal ^ ((isIntegralAdjoin_3 v t + m - 1) / m) := hle hy
        have hvalImpl := (HeightOneSpectrum.intValuation_le_pow_iff_mem v y _).2 hyv
        rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)] at hvalImpl
        have hq := Nat.div_add_mod (isIntegralAdjoin_3 v t + m - 1) m
        have hr := Nat.mod_lt (isIntegralAdjoin_3 v t + m - 1) (by omega : 0 < m)
        have hle : (isIntegralAdjoin_3 v t : ℤ) ≤ (m : ℤ) * (((isIntegralAdjoin_3 v t + m - 1) / m : ℕ) : ℤ) := by
          have : isIntegralAdjoin_3 v t ≤ m * ((isIntegralAdjoin_3 v t + m - 1) / m) := by omega
          exact_mod_cast this
        calc v.valuation F t * v.valuation F (y : F) ^ m
            ≤ WithZero.exp ((isIntegralAdjoin_3 v t : ℕ) : ℤ) *
                WithZero.exp (-(((isIntegralAdjoin_3 v t + m - 1) / m : ℕ) : ℤ)) ^ m :=
              mul_le_mul' (valuationLeWithZero_2 v t) (pow_le_pow_left' hvalImpl m)
          _ = WithZero.exp ((isIntegralAdjoin_3 v t : ℤ) - m * (((isIntegralAdjoin_3 v t + m - 1) / m : ℕ) : ℤ)) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
          _ ≤ 1 := by rw [WithZero.exp_le_one_iff]; linarith
      · calc v.valuation F t * v.valuation F (y : F) ^ m ≤ 1 * 1 ^ m :=
              mul_le_mul' (hS v hvImpl) (pow_le_pow_left' (HeightOneSpectrum.valuation_le_one (K := F) v y) m)
          _ = 1 := by rw [one_pow, one_mul]
  exact ⟨x, hx⟩

theorem idealLeExp (S : Finset (HeightOneSpectrum (𝓞 F))) {t : F} (ht : t ≠ 0) :
    ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ isIntegralAdjoin_3 v t : ℕ) : ℝ) ≤
      Real.exp (finrank ℚ F * AbcStatement.ht t - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))) := by
  obtain ⟨a', c', hIsFractionRingDivSurjective, hdivImpl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hIsFractionRingDivSurjective
  have blowupInProof : (a' : F) / (c' : F) = t := hdivImpl
  have hAbsNorm : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have addBoundCls : (a' : F) = t * c' := by rw [← blowupInProof]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hJImpl⟩ := (Ideal.dvd_iff_le).2 hle
  have hIdealDistinct_8 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJne : J ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hJImpl; exact hIdealDistinct_8 hJImpl
  have hDne : Ideal.span {a', c'} ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at hJImpl; exact hIdealDistinct_8 hJImpl
  have key : (S.inf fun v => v.asIdeal ^ isIntegralAdjoin_3 v t) = ∏ v ∈ S, v.asIdeal ^ isIntegralAdjoin_3 v t :=
    HeightOneSpectrum.inf_pow_eq_prod S (fun v => isIntegralAdjoin_3 v t) (fun v => v) (fun _ _ _ _ h => h)
  have hIdealEqBy_2 : J ≤ ∏ v ∈ S, v.asIdeal ^ isIntegralAdjoin_3 v t := by
    rw [← key]
    refine Finset.le_inf fun v _ y hy => yMemAsIdeal ht ?_
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hJImpl]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast congrArg (fun r : 𝓞 F => (r : F)) hz
    have hzt : t * (y : F) = z := by
      apply mul_right_cancel₀ hAbsNorm; rw [hz', addBoundCls]; ring
    rw [hzt]; exact HeightOneSpectrum.valuation_le_one (K := F) v z
  have hIdealDistinct_12 : Ideal.absNorm J ≠ 0 := fun h => hJne (Ideal.absNorm_eq_zero_iff.1 h)
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hIdealEqBy_2
  rw [map_prod] at hdvd
  simp only [map_pow] at hdvd
  have hle' : ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ isIntegralAdjoin_3 v t : ℕ) : ℝ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hIdealDistinct_12) hdvd
  refine hle'.trans (le_of_eq ?_)
  have hIdealEqPosOfNeZero_4 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hIdealDistinct_12
  have hIdealEqBy_12 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hDne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : Arithmetic.F.normFinrank c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hJImpl, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold Arithmetic.F.normFinrank
    rw [← Real.log_mul hIdealEqBy_12.ne' hIdealEqPosOfNeZero_4.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  have hF1Impl := Arithmetic.F.finrankCastPos_2 F a' c' hc0
  rw [blowupInProof, hnorm] at hF1Impl
  rw [← Real.exp_log hIdealEqPosOfNeZero_4]; congr 1; linarith

theorem idealBound_29 (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F) (m : ℕ) :
    Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ ((isIntegralAdjoin_3 v t + m - 1) / m)) ^ m ≤
      (∏ v ∈ S, Ideal.absNorm v.asIdeal ^ isIntegralAdjoin_3 v t) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ m := by
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => ?_
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  rw [map_pow, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hN (by have := Nat.div_mul_le_self (isIntegralAdjoin_3 v t + m - 1) m; omega)

theorem finrankEqInfinitePlace {y : 𝓞 F} (hy : y ≠ 0) :
    Arithmetic.F.normFinrank y = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) := by
  have nonnegativeGt : (y : F) ≠ 0 := by exact_mod_cast hy
  unfold Arithmetic.F.normFinrank
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  have h3 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (y : F) ^ w.mult := by
    rw [h1, ← h2]; push_cast; rfl
  rw [h3, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.2 nonnegativeGt) _).ne')]
  exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _

theorem logBound_5 {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 * m * d ≤ (10 * m * d) ^ 3 ∧ 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ (10 * m * d) ^ 3 ∧
      2 * m * ((d + 2) ^ 2 + 1) ≤ (10 * m * d) ^ 3 := by
  have hMBound : m ≤ m ^ 3 := by simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by norm_num)
  have hD3EqAdd : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have hmdImpl : m * d ^ 2 ≤ m ^ 3 * d ^ 3 := mul_le_mul hMBound hD3EqAdd (by positivity) (by positivity)
  have h1 : (d + 2) ^ 2 + 2 * d + 4 ≤ 15 * d ^ 2 := by nlinarith
  have h2 : 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ 30 * (m * d ^ 2) := by nlinarith
  have h3 : (10 * m * d) ^ 3 = 1000 * (m ^ 3 * d ^ 3) := by ring
  have h4 : d ≤ d ^ 2 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 2 by norm_num)
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith


theorem mvPolynomialIdentity_10 {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} {Y : ℝ} (ht0Impl : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1)
    (hY : 1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Y) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧
      ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (AbcStatement.ht t + 2 * m * Y - Real.log (max 1 (w t))) := by
  have hFinrankEqFinrankPos : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have algebraMapInProof_146 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  obtain ⟨σ, hRoots_5⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  rw [hRoots_5] at algebraMapInProof_146 hY
  have hOneLeLogDiscr : Arithmetic.modularFormCard.logDiscr F = 1 + Real.log |(discr F : ℝ)| := rfl
  have hsmImpl : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin := idealLeExp S ht0Impl
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  obtain ⟨L, hL⟩ : ∃ L, AbcStatement.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  have aevalInProof_81 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, hBEqMatrix⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((isIntegralAdjoin_3 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have hbmImpl := idealBound_29 S t m
  rw [hBEqMatrix] at hbmImpl
  have hMulIdentityNonneg : Ideal.absNorm b ≠ 0 := by
    rw [← hBEqMatrix, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (aevalInProof_81 v)
  have hb : b ≠ ⊥ := fun h0 => hMulIdentityNonneg (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← hRoots_5, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (aevalInProof_81 v))).symm
  have hIdealEqBy_21 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ isIntegralAdjoin_3 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast hbmImpl
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have hMulIdentityLePow : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact hIdealEqBy_21
  obtain ⟨T, hT⟩ : ∃ T : InfinitePlace F → ℝ,
      T = fun w => Real.exp (-Arithmetic.modularFormCard.logDiscr F + (L - Real.log (max 1 (w t))) / m) := ⟨_, rfl⟩
  have hcondImpl : (Ideal.absNorm b : ℝ) ≤ ∏ w, T w ^ w.mult := by
    have e2 : ∏ w, T w ^ w.mult =
        Real.exp (-((finrank ℚ F : ℝ) * Arithmetic.modularFormCard.logDiscr F) + ((finrank ℚ F : ℝ) * L - Λ) / m) := by
      rw [hT]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      have : ∀ w : InfinitePlace F, (w.mult : ℝ) * (-Arithmetic.modularFormCard.logDiscr F + (L - Real.log (max 1 (w t))) / m) =
          (w.mult : ℝ) * (-Arithmetic.modularFormCard.logDiscr F + L / m) - (w.mult : ℝ) * Real.log (max 1 (w t)) / m :=
        fun w => by ring
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, hsmImpl, ← Finset.sum_div, hΛ]
      ring
    rw [e2]
    refine hMulIdentityLePow.trans (Real.exp_le_exp.2 ?_)
    have e3Impl : ((finrank ℚ F : ℝ) * L - Λ) / m - ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) / m =
        2 * (finrank ℚ F : ℝ) * Y := by
      rw [← hL]; field_simp; ring
    have k1Impl : σ ≤ (finrank ℚ F : ℝ) * σ := le_mul_of_one_le_left algebraMapInProof_146 hFinrankEqFinrankPos
    have k2Impl : (finrank ℚ F : ℝ) * (Arithmetic.modularFormCard.logDiscr F + σ) ≤ (finrank ℚ F : ℝ) * Y :=
      mul_le_mul_of_nonneg_left (by rw [hOneLeLogDiscr]; linarith) (by linarith)
    have k3 : 0 ≤ (finrank ℚ F : ℝ) * Y := mul_nonneg (by linarith) (by linarith [Real.log_nonneg hD])
    linarith
  obtain ⟨u, hubImpl, hu0, huw⟩ :=
    Arithmetic.F.finrankFinrankPos_7 F b hb T (fun w => by rw [hT]; exact Real.exp_pos _) hcondImpl
  rw [← hBEqMatrix] at hubImpl
  obtain ⟨x, hx⟩ := powIdentity_282 hm hS hubImpl
  refine ⟨x, u, hu0, hx, fun w => ?_⟩
  have hw := huw w
  rw [hT] at hw
  simp only at hw
  rw [← Real.exp_add, add_neg_cancel_left] at hw
  rw [map_pow, hL]
  calc w (u : F) ^ m ≤ Real.exp ((L - Real.log (max 1 (w t))) / m) ^ m :=
        pow_le_pow_left₀ (w.1.nonneg _) hw m
    _ = Real.exp (L - Real.log (max 1 (w t))) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]

theorem logLeFinrank_13 {t : F} {m : ℕ} {L : ℝ} (ht2Impl : ∀ w : InfinitePlace F, 1 / 2 ≤ w t) (ht0Impl : t ≠ 0)
    {x u : 𝓞 F} (hu0 : u ≠ 0) (hx : (x : F) = t * (u : F) ^ m)
    (infinitePlaceInProof_46 : ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (L - Real.log (max 1 (w t)))) :
    Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) ≤ finrank ℚ F * (L - AbcStatement.ht t) ∧
      (finrank ℚ F : ℝ) * AbcStatement.ht t - finrank ℚ F ≤ Arithmetic.F.normFinrank x := by
  have hsmImpl : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero ht0Impl (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hum : ((u ^ m : 𝓞 F) : F) = (u : F) ^ m := by push_cast; rfl
  have hPowNePowNeZero_11 : u ^ m ≠ 0 := pow_ne_zero _ hu0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  have hfr := Arithmetic.F.finrankCastPos_2 F x (u ^ m) hPowNePowNeZero_11
  have hxt : (x : F) / ((u ^ m : 𝓞 F) : F) = t := by rw [hum, hx]; field_simp
  rw [hxt, hΛ] at hfr
  have hArithmeticEqBy_7 : Arithmetic.F.normFinrank (u ^ m) ≤ (finrank ℚ F : ℝ) * L - Λ := by
    rw [finrankEqInfinitePlace hPowNePowNeZero_11, ← hΛ, ← hsmImpl L, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hum, Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF))]
    exact infinitePlaceInProof_46 w
  have hA0Impl : Ideal.span {x, u ^ m} ≠ ⊥ := by
    intro h0
    have : x ∈ Ideal.span {x, u ^ m} := Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have hLogEqLogNatCastNonneg_16 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) := Real.log_natCast_nonneg _
  have hLogEqLogLeSubOneOfPos_5 : Arithmetic.F.normFinrank x =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w t) + Arithmetic.F.normFinrank (u ^ m) := by
    rw [finrankEqInfinitePlace hx0, finrankEqInfinitePlace hPowNePowNeZero_11, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hx, hum, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 ht0Impl).ne'
      (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF)).ne', mul_add]
  have hs : ∑ w : InfinitePlace F, (w.mult : ℝ) * (-1) ≤ ∑ w : InfinitePlace F,
      ((w.mult : ℝ) * Real.log (w t) - (w.mult : ℝ) * Real.log (max 1 (w t))) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases le_total 1 (w t) with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1, Real.log_one, sub_zero]
      have h4 := Real.log_le_log (by norm_num) (ht2Impl w)
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
  rw [hsmImpl, Finset.sum_sub_distrib, hΛ] at hs
  constructor
  · rw [mul_sub]; linarith
  · linarith

end RedData

open RedData in
theorem finrankFinrankPos_17 : RedData := by
  intro d m F _ _ S t Y hd hm ht2Impl hS hY
  subst hd
  have hFinrankEqFinrankPos : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
  have hInfinitePlace_4 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := ht2Impl w.embedding; rwa [w.norm_embedding_eq] at this
  have ht0Impl : t ≠ 0 := by
    intro h0
    have := hInfinitePlace_4 (inferInstance : Nonempty (InfinitePlace F)).some
    rw [h0, map_zero] at this; norm_num at this
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have algebraMapInProof_146 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hHahnSeriesIdentity : 1 + Real.log |(discr F : ℝ)| ≤ Y := by linarith
  have hAddEqAbsNonneg : 0 ≤ Y := by linarith
  have hh : 0 ≤ AbcStatement.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, infinitePlaceInProof_46⟩ := mvPolynomialIdentity_10 ht0Impl hm hS hY
  obtain ⟨hLogEqLogNonneg_53, hlowerImpl⟩ := logLeFinrank_13 hInfinitePlace_4 ht0Impl hu0 hx infinitePlaceInProof_46
  obtain ⟨L, hL⟩ : ∃ L, AbcStatement.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  rw [hL] at infinitePlaceInProof_46 hLogEqLogNonneg_53
  have hL0Impl : 0 ≤ L := by rw [← hL]; positivity
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero ht0Impl (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L := fun w => by
    have hwt : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    rw [hx, map_mul]
    calc w t * w ((u : F) ^ m) ≤ Real.exp (Real.log (max 1 (w t))) * Real.exp (L - Real.log (max 1 (w t))) :=
          mul_le_mul hwt (infinitePlaceInProof_46 w) (w.1.nonneg _) (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have hLogIdentity_144 : Arithmetic.modularFormCard.varLocalHeight x ≤ L := Arithmetic.F.sBound_11 x L hL0Impl hwx
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (L / m) := fun w => by
    have h1 : w (u : F) ^ m ≤ Real.exp (L / m) ^ m := by
      rw [← map_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
      refine (infinitePlaceInProof_46 w).trans (Real.exp_le_exp.2 ?_)
      linarith [Real.log_nonneg (le_max_left 1 (w t))]
    exact (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 h1
  have hLogEqBy_29 : Arithmetic.modularFormCard.varLocalHeight u ≤ L / m := Arithmetic.F.sBound_11 u _ (div_nonneg hL0Impl hmpos.le) hwu
  have hArithmeticEqBy_9 : (m : ℝ) * Arithmetic.modularFormCard.varLocalHeight u ≤ L := by
    have := mul_le_mul_of_nonneg_left hLogEqBy_29 hmpos.le
    rwa [mul_div_cancel₀ _ hm0] at this
  obtain ⟨A0Impl, hA0Impl⟩ : ∃ A0Impl : Ideal (𝓞 F), Ideal.span {x, u ^ m} = A0Impl := ⟨_, rfl⟩
  rw [hA0Impl] at hLogEqLogNonneg_53
  have hBotDistinct_6 : A0Impl ≠ ⊥ := by
    intro h0
    have : x ∈ A0Impl := hA0Impl ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have hIdealDistinct_6 : Ideal.absNorm A0Impl ≠ 0 := fun h0 => hBotDistinct_6 (Ideal.absNorm_eq_zero_iff.1 h0)
  have hIdealEqPosOfNeZero_5 : (0 : ℝ) < Ideal.absNorm A0Impl := by exact_mod_cast Nat.pos_of_ne_zero hIdealDistinct_6
  have hLogEqBy_340 : Real.log (Ideal.absNorm A0Impl : ℝ) ≤ 2 * m * (finrank ℚ F : ℝ) * Y := by
    have e : (finrank ℚ F : ℝ) * (L - AbcStatement.ht t) = 2 * m * (finrank ℚ F : ℝ) * Y := by rw [← hL]; ring
    linarith
  have hIdealIdentity_65 : (((Ideal.absNorm A0Impl : ℕ) : 𝓞 F) : F) = ((Ideal.absNorm A0Impl : ℤ) : F) := by push_cast; rfl
  have hHouseEqIdeal : house ((((Ideal.absNorm A0Impl : ℕ) : 𝓞 F)) : F) = Ideal.absNorm A0Impl := by
    rw [hIdealIdentity_65, house_intCast]; simp
  have hmem : ((Ideal.absNorm A0Impl : ℕ) : 𝓞 F) ∈ Ideal.span {u, x} := by
    have h1 : A0Impl ≤ Ideal.span {u, x} := by
      rw [← hA0Impl, Ideal.span_le]
      intro z hz
      rcases hz with rfl | hz
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) m (by omega)
    exact h1 (Ideal.absNorm_mem A0Impl)
  have hMBound_7 : Y ≤ m * Y := le_mul_of_one_le_left hAddEqAbsNonneg hm1
  have hOneIdentity_12 : 1 + Real.log |(discr F : ℝ)| ≤ 2 * m * Y := by linarith
  have hxh : house (x : F) ≤ Real.exp (AbcStatement.ht t + 2 * m * Y) :=
    (Arithmetic.D.NumberFieldDenMvPolynomialCofData.houseLeExp x).trans (Real.exp_le_exp.2 (by linarith))
  have houseInProof_9 : house (u : F) ≤ Real.exp (AbcStatement.ht t + 2 * (2 * m * Y)) := by
    refine (Arithmetic.D.NumberFieldDenMvPolynomialCofData.houseLeExp u).trans (Real.exp_le_exp.2 ?_)
    have e4 : L / m = AbcStatement.ht t / m + 2 * Y := by rw [← hL]; field_simp
    have e5 : AbcStatement.ht t / m ≤ AbcStatement.ht t := div_le_self hh hm1
    linarith
  have houseInProof_8 : house (((Ideal.absNorm A0Impl : ℕ) : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * (2 * m * Y)) := by
    rw [hHouseEqIdeal, ← Real.exp_log hIdealEqPosOfNeZero_5]
    refine Real.exp_le_exp.2 ?_
    have e : (finrank ℚ F : ℝ) * (2 * m * Y) = 2 * m * (finrank ℚ F : ℝ) * Y := by ring
    linarith
  have hNormIdentity_7 : (0 : ℝ) < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 hx0)
  have isIntegralInProof_183 : Real.exp (finrank ℚ F * AbcStatement.ht t - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log hNormIdentity_7]; exact Real.exp_le_exp.2 (by unfold Arithmetic.F.normFinrank at hlowerImpl; linarith)
  have hlpImpl : Arithmetic.F.normFinrank x ≤ Arithmetic.intLogHeight (Algebra.norm ℤ x) := by
    unfold Arithmetic.F.normFinrank Arithmetic.intLogHeight; exact Real.log_le_log hNormIdentity_7 (le_max_right _ _)
  obtain ⟨u₁, lamSubmodule, hrel, hu₂, hu₁⟩ :=
    Arithmetic.D.NumberFieldDenMvPolynomialCofData.lamSubmoduleEqHouse x u _ hx0 hh hOneIdentity_12 hxh houseInProof_9 houseInProof_8 isIntegralInProof_183 hmem
  obtain ⟨c1, c2, c3Impl⟩ := logBound_5 hFinrankEqFinrankPos hm1
  have hLmNonneg : Arithmetic.modularFormCard.varLocalHeight ((Ideal.absNorm A0Impl : ℕ) : 𝓞 F) = Real.log (Ideal.absNorm A0Impl : ℝ) := by
    unfold Arithmetic.modularFormCard.varLocalHeight
    rw [hHouseEqIdeal, max_eq_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hIdealDistinct_6)]
  have hb1 : 2 * m * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have : 2 * (m : ℝ) ≤ 2 * m * finrank ℚ F := le_mul_of_one_le_right (by positivity) hFinrankEqFinrankPos
    exact mul_le_mul_of_nonneg_right (this.trans c1) hAddEqAbsNonneg
  have hb2 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) ≤
      (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right c2 hAddEqAbsNonneg; linarith
  have coeffInProof_53 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right c3Impl hAddEqAbsNonneg; linarith
  have realInProof_35 : 2 * m * (finrank ℚ F : ℝ) * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y :=
    mul_le_mul_of_nonneg_right c1 hAddEqAbsNonneg
  have hk2Impl : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) := by positivity
  have hk3 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) := by positivity
  refine ⟨x, u, u₁, lamSubmodule, ((Ideal.absNorm A0Impl : ℕ) : 𝓞 F), hx, hx0, hu0, ?_, hrel.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun r : 𝓞 F => (r : F)) h0
    simp only [hIdealIdentity_65, map_zero] at this
    exact hIdealDistinct_6 (by exact_mod_cast this)
  · linarith
  · linarith
  · have := Arithmetic.D.NumberFieldDenMvPolynomialCofData.logBound_21 u₁ (by linarith) hu₁; linarith
  · have := Arithmetic.D.NumberFieldDenMvPolynomialCofData.logBound_21 lamSubmodule (by linarith) hu₂; linarith
  · rw [hLmNonneg]; linarith
  · linarith

end Arithmetic.IntegralPoints
