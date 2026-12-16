module
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.ArithmeticAbelianHeightsCondition
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.AsIdealMembership

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height MvPolynomial IsDedekindDomain Module

public theorem cardLog_5 : NumberFieldFinrankCondition_206 := by
  classical
  intro d g ι _
  obtain ⟨D₀, finsuppSingle_53⟩ := mvPolynomialMemAsIdeal d g ι
  set k : ℕ := Fintype.card ι with hk
  set c : ℝ := d + 1 with hc
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log c with hβ
  have hc1 : 1 ≤ c := by rw [hc]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have ha1Impl : 1 ≤ a := one_le_pow₀ (by linarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀)])
  have filterInProof_54 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀)])
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have hLogEqMulNonneg : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  set FrameElimCondition : ℝ := (k + 1) * a * (β + 2 + D₀) + g + Real.log k + 1 with hMeasurableConditionIdentity
  have hMaxEqAdd : (g : ℝ) ≤ FrameElimCondition := by
    have : 0 ≤ (k + 1) * a * (β + 2 + D₀) := by positivity
    linarith
  refine ⟨FrameElimCondition, fun L _ _ hL ω S hValueNeZero_18 hint hprim => ?_⟩
  set n : ℝ := (finrank ℚ L : ℝ) with hn
  have hn0Impl : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hswap : ∀ y : L, logHeight ![(1 : L), y] = logHeight₁ y := fun y => by
    rw [logHeight_swap, logHeight₁_eq_logHeight]
  simp only [hswap]
  set T : ℝ := ∑ f, logHeight₁ (ω f) with hT
  have hT0Impl : 0 ≤ T := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hC0Impl : 0 ≤ FrameElimCondition := by positivity
  let ω' : ι → 𝓞 L := fun f => ⟨ω f, hint f⟩
  have hInProof : ∀ f, algebraMap (𝓞 L) L (ω' f) = ω f := fun _ => rfl
  rcases S.eq_empty_or_nonempty with rfl | hS
  ·
    obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hValueNeZero_18
    have hf₀' : ω f₀ ≠ 0 := by simpa using hf₀
    let A : ι → L := Pi.single f₀ (ω f₀ ^ g)⁻¹
    refine ⟨A, ?_, by simp, fun f => ?_⟩
    · rw [Fintype.sum_eq_single f₀ (fun f hf => by simp [A, hf])]
      simpa [A] using inv_mul_cancel₀ (pow_ne_zero g hf₀')
    · have hA : logHeight₁ (A f) ≤ g * T := by
        by_cases hf : f = f₀
        · subst hf
          rw [show A f = (ω f ^ g)⁻¹ by simp [A], logHeight₁_inv, logHeight₁_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ _))
            (Nat.cast_nonneg g)
        · rw [show A f = 0 by simp [A, hf], logHeight₁_zero]
          positivity
      simp only [Finset.sum_empty, zero_add, mul_one]
      have h1 : (g : ℝ) * T ≤ FrameElimCondition * T := mul_le_mul_of_nonneg_right hMaxEqAdd hT0Impl
      have h2 : 0 ≤ FrameElimCondition * Real.log |(discr L : ℝ)| := mul_nonneg hC0Impl hδ
      have h3 : 0 ≤ FrameElimCondition * n := mul_nonneg hC0Impl hn0Impl
      have h4 : FrameElimCondition * (T + Real.log |(discr L : ℝ)| + n) =
          FrameElimCondition * T + FrameElimCondition * Real.log |(discr L : ℝ)| + FrameElimCondition * n := by ring
      linarith
  have hHeightOneSpectrumMemAsIdeal : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      ∃ f, ω' f ∉ w.asIdeal := by
    intro q hq w hw
    obtain ⟨f, hf⟩ := hprim q hq w hw
    refine ⟨f, ?_⟩
    rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L), hInProof]
    exact hf
  have key : ∀ q ∈ S, ∃ Φ : ι → MvPolynomial ι ℤ, (∀ f, (Φ f).totalDegree ≤ D₀) ∧
      (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ c) ∧
      ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∑ f, aeval ω' (Φ f) * ω' f ^ g ∉ w.asIdeal := by
    intro q hq
    by_cases hNatDegreeStrictBound : (q : ℕ) ≤ d
    · obtain ⟨Φ, h1, h2, h3⟩ := finsuppSingle_53 L hL ω' q q.prop hNatDegreeStrictBound (hHeightOneSpectrumMemAsIdeal q hq)
      exact ⟨Φ, h1, fun f m => (h2 f m).trans hc1, h3⟩
    · obtain ⟨l, hl, hw⟩ :=
        heightOneSpectrumMemAsIdeal_3 d g ι L hL ω' q q.prop (not_le.mp hNatDegreeStrictBound) (hHeightOneSpectrumMemAsIdeal q hq)
      refine ⟨fun f => MvPolynomial.C (l f : ℤ),
        fun f => by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun f m => ?_,
        fun w hqw => by simpa using hw w hqw⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [hc]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (l f : ℝ) ≤ d := by exact_mod_cast hl f
        linarith
      · simp only [Int.cast_zero, abs_zero]
        linarith
  choose! keyInProof_8 hNatDegreeEqFinrank coeffInProof_58 hContinuousWithinAtGt using key
  obtain ⟨e, he1, he0, hProdBound_2⟩ := prodBound_8 S
  set Φ : ι → MvPolynomial ι ℤ := fun f => ∑ q ∈ S, MvPolynomial.C (e q) * keyInProof_8 q f with hΦ
  set B : ι → 𝓞 L := fun f => aeval ω' (Φ f) with hB
  set x : 𝓞 L := ∑ f, B f * ω' f ^ g with hx
  set X : Nat.Primes → 𝓞 L := fun q => ∑ f, aeval ω' (keyInProof_8 q f) * ω' f ^ g with hX
  have hAddLeX : x = ∑ q ∈ S, (e q : 𝓞 L) * X q := by
    simp only [hx, hB, hΦ, hX, map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    simp [mul_assoc]
  have hxw : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      x ∉ w.asIdeal := by
    intro q hq w hw hxmemImpl
    apply hContinuousWithinAtGt q hq w hw
    have hsplit : x = X q + ((e q - 1 : ℤ) : 𝓞 L) * X q + ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hAddLeX, ← Finset.add_sum_erase S _ hq]
      push_cast
      ring
    have hAsIdealEqBy : ∀ z : ℤ, ((q : ℕ) : ℤ) ∣ z → (z : 𝓞 L) ∈ w.asIdeal := by
      rintro z ⟨t, rfl⟩
      push_cast
      exact w.asIdeal.mul_mem_right _ hw
    have h1 : ((e q - 1 : ℤ) : 𝓞 L) * X q ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ (hAsIdealEqBy _ (he1 q hq))
    have h2 : ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p ∈ w.asIdeal :=
      w.asIdeal.sum_mem fun p hp => w.asIdeal.mul_mem_right _
        (hAsIdealEqBy _ (he0 p (Finset.mem_of_mem_erase hp) q hq (Finset.ne_of_mem_erase hp).symm))
    have h3 : X q = x - ((e q - 1 : ℤ) : 𝓞 L) * X q - ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hsplit]
      ring
    show X q ∈ w.asIdeal
    rw [h3]
    exact w.asIdeal.sub_mem (w.asIdeal.sub_mem hxmemImpl h1) h2
  obtain ⟨q₀, hq₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := asIdealMembership L q₀ q₀.prop
  have hx0 : x ≠ 0 := fun h => hxw q₀ hq₀ w₀ hw₀ (h ▸ w₀.asIdeal.zero_mem)
  set periodPairWeierstrassP_2 : L := algebraMap (𝓞 L) L x with hxL
  have hRootDistinct_2 : periodPairWeierstrassP_2 ≠ 0 := by
    rw [hxL, ← map_zero (algebraMap (𝓞 L) L)]
    exact (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hx0
  refine ⟨fun f => algebraMap (𝓞 L) L (B f) / periodPairWeierstrassP_2, ?_, ?_, fun f => ?_⟩
  · have hsum : ∑ f, algebraMap (𝓞 L) L (B f) / periodPairWeierstrassP_2 * ω f ^ g = periodPairWeierstrassP_2 / periodPairWeierstrassP_2 := by
      rw [hxL, hx, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, hInProof]
      ring
    rw [hsum, div_self hRootDistinct_2]
  · intro f q hq w hw
    have hvImpl : w.valuation L periodPairWeierstrassP_2 = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (hxw q hq w hw)
    rw [map_div₀, hvImpl, div_one]
    exact w.valuation_le_one _
  set PrImpl : ℝ := ∏ p ∈ S, ((p : ℕ) : ℝ) with primeInProof_32
  set sq : ℝ := ∑ p ∈ S, Real.log ((p : ℕ) : ℝ) with hsq
  have hp1 : ∀ p : Nat.Primes, (1 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
    exact_mod_cast p.prop.one_lt.le
  have hProdIdentity_11 : PrImpl = ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) := by
    rw [primeInProof_32]
    push_cast
    rfl
  have coreInProof_93 : 2 ^ S.card ≤ ∏ p ∈ S, (p : ℕ) :=
    Finset.pow_card_le_prod S _ 2 fun p _ => p.prop.two_le
  have hPowEqOneLePow_43 : 1 ≤ PrImpl := by
    rw [hProdIdentity_11]
    exact_mod_cast (Nat.one_le_two_pow).trans coreInProof_93
  have hLogIdentity_221 : Real.log PrImpl = sq := by
    rw [primeInProof_32, Real.log_prod]
    exact fun p _ => by linarith [hp1 p]
  have hSqrtEqMulNonneg : 0 ≤ sq := Finset.sum_nonneg fun p _ => Real.log_nonneg (hp1 p)
  have hcard : (S.card : ℝ) ≤ PrImpl := by
    rw [hProdIdentity_11]
    exact_mod_cast (Nat.lt_two_pow_self).le.trans coreInProof_93
  have hdegImpl : ∀ f, (Φ f).totalDegree ≤ D₀ := fun f => by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hNatDegreeEqFinrank q hq f
  have hcoeff : ∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ PrImpl * PrImpl * c := fun f m => by
    have hcmImpl : (Φ f).coeff m = ∑ q ∈ S, e q * (keyInProof_8 q f).coeff m := by
      simp only [hΦ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [hcmImpl]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have htermImpl : ∀ q ∈ S, |(e q : ℝ) * ((keyInProof_8 q f).coeff m : ℝ)| ≤ PrImpl * c := fun q hq => by
      rw [abs_mul]
      have he : |(e q : ℝ)| ≤ PrImpl := by
        rw [abs_of_nonneg (by exact_mod_cast (hProdBound_2 q hq).1), primeInProof_32]
        exact_mod_cast (hProdBound_2 q hq).2
      exact mul_le_mul he (coeffInProof_58 q hq f m) (abs_nonneg _) (by linarith)
    refine (Finset.sum_le_sum htermImpl).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : 0 ≤ PrImpl * c := by positivity
    nlinarith
  have hc2Impl : 1 ≤ PrImpl * PrImpl * c := by
    have : 1 ≤ PrImpl * PrImpl := one_le_mul_of_one_le_of_one_le hPowEqOneLePow_43 hPowEqOneLePow_43
    nlinarith
  set R : ℝ := a * (n * (k * Real.log (D₀ + 1) + Real.log (PrImpl * PrImpl * c)) + D₀ * T) with hR
  have coeffInProof_57 : ∀ f, logHeight₁ (algebraMap (𝓞 L) L (B f)) ≤ R := fun f => by
    have logHeightLeFinrank : algebraMap (𝓞 L) L (B f) = aeval ω (Φ f) := by
      rw [hB, ← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [logHeightLeFinrank]
    exact logHeightLeFinrank_7 ω (Φ f) D₀ (PrImpl * PrImpl * c) (hdegImpl f) (hcoeff f) hc2Impl
  have hxh : logHeight₁ periodPairWeierstrassP_2 ≤ n * Real.log k + (k * R + g * T) := by
    have hxs : periodPairWeierstrassP_2 = ∑ f, algebraMap (𝓞 L) L (B f) * ω f ^ g := by
      rw [hxL, hx, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, hInProof]
    rw [hxs]
    refine (logHeight₁_sum_le _ _).trans ?_
    rw [totalWeight_eq_finrank, Finset.card_univ, ← hk, ← hn]
    gcongr
    refine (Finset.sum_le_sum fun f _ => (logHeight₁_mul_le _ _).trans
      (add_le_add (coeffInProof_57 f) (logHeight₁_pow (ω f) g).le)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hk, nsmul_eq_mul,
      ← Finset.mul_sum]
  have coeffInProof_56 : logHeight₁ (algebraMap (𝓞 L) L (B f) / periodPairWeierstrassP_2) ≤
      R + (n * Real.log k + (k * R + g * T)) := by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    exact add_le_add (coeffInProof_57 f) hxh
  refine coeffInProof_56.trans ?_
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), hLogIdentity_221]
  have hA1 : (k + 1) * a * β + Real.log k ≤ FrameElimCondition := by
    have : 0 ≤ (k + 1) * a * (2 + D₀) := by positivity
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have : (k + 1) * a * (β + 2 + D₀) = (k + 1) * a * β + (k + 1) * a * (2 + D₀) := by ring
    linarith
  have hA2 : 2 * (k + 1) * a ≤ FrameElimCondition := by
    have : 0 ≤ (k + 1) * a * (β + D₀) := by positivity
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have : (k + 1) * a * (β + 2 + D₀) = 2 * (k + 1) * a + (k + 1) * a * (β + D₀) := by ring
    linarith
  have hA3 : (k + 1) * a * D₀ + g ≤ FrameElimCondition := by
    have : 0 ≤ (k + 1) * a * (β + 2) := by positivity
    have : (k + 1) * a * (β + 2 + D₀) = (k + 1) * a * D₀ + (k + 1) * a * (β + 2) := by ring
    linarith
  have hContDiffEqContDiffId : 0 ≤ n * sq := mul_nonneg hn0Impl hSqrtEqMulNonneg
  calc _ = ((k + 1) * a * β + Real.log k) * n + (2 * (k + 1) * a) * (n * sq) +
        ((k + 1) * a * D₀ + g) * T := by rw [hβ]; ring
    _ ≤ FrameElimCondition * n + FrameElimCondition * (n * sq) + FrameElimCondition * T := by
        gcongr
    _ ≤ FrameElimCondition * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) := by
        have := mul_nonneg hC0Impl hδ
        have : FrameElimCondition * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) =
            FrameElimCondition * n + FrameElimCondition * (n * sq) + FrameElimCondition * T + FrameElimCondition * Real.log |(discr L : ℝ)| := by ring
        linarith

end Arithmetic.AbelianHeights
