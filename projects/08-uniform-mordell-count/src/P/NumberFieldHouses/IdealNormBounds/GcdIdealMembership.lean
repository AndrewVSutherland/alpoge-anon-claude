import P.NumberFieldHouses.IdealNormBounds.FinrankIdeal
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

theorem powLeMul_68 (x : ℤ) : ∀ n : ℕ, intLogHeight (x ^ n) ≤ n * intLogHeight x
  | 0 => by simp [intLogHeight]
  | n + 1 => by
    rw [pow_succ]
    have h1 := arithmeticBound (x ^ n) x
    have h2 := powLeMul_68 x n
    push_cast
    linarith

theorem logIdentity_243 (n : ℤ) (hn : n ≠ 0) : intLogHeight n = Real.log |(n : ℝ)| := by
  unfold intLogHeight
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem oneBound_378 (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

set_option maxHeartbeats 1000000 in
theorem gcdIdealMembership : FinrankCondition_9 := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, toAffinePoint, boundedDegreePolynomial, bbImpl, hGcdIdealMembership, gcd, idealMembership, ⟨hSingleIdentity_21, hSingleIdentity_24, hSingleIdentity_22⟩, ⟨oneLeNorm, hTuple, hHouse_14⟩, ⟨semiconjByMatrix, subgroupSubmoduleSubgroup, hSubmodule_17⟩,
    ⟨lintInProof_6, lintInProof_4, lintInProof_5⟩, ⟨lintInProof, lintInProof_3, lintInProof_2⟩, hLogBound_16, hFinrankBound⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, hsbImpl, hM0Impl⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := fun x y => (hL F x y).1
  have andMono_3 : ∀ x y : 𝓞 F, varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := fun x y => (hL F x y).2.1
  have negNeZeroPowIdentity : ∀ x : 𝓞 F, varLocalHeight (-x) = varLocalHeight x := fun x => (hL F x 0).2.2.1
  have hLint_4 : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => (hL F x 0).2.2.2.1
  have lDvdF : ∀ x y : 𝓞 F, y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have hNormFinrankIdentity_5 : ∀ x : 𝓞 F, x ≠ 0 → normFinrank x ≤ (finrank ℚ F : ℝ) * varLocalHeight x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intLogHeight n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, varLocalHeight (x - y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := fun x y => by
    have := andMono_3 x (-y)
    rw [negNeZeroPowIdentity y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL1Impl : 1 ≤ logDiscr F := oneBound_5 F
  have hr2Impl : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold arithmeticAbelianHeights_7; push_cast; ring
  have hcF : ((arithmeticInProof_18 (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((arithmeticAbelianHeights_7 (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold arithmeticInProof_18; push_cast; ring
  set L : ℝ := logDiscr F with hlength
  set H : ℝ := AbcStatement.ht X with hHH
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have hd0Impl : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have hL0Impl : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hr3Impl : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left hr3Impl hr0
      _ = r ^ 4 := by ring
  have hPowIdentity_580 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have hD3EqAdd : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have hE1 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have hFinrankEqMulNonneg_5 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg hd0Impl hPowIdentity_580
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right hr4 hd0Impl
  have tof : ∀ c : ℝ, c ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc hL0Impl
  have hEvalEqBy : 1 * L ≤ T := tof 1 (by linarith)
  have hFinrankEqTof_3 : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have matrixInProof_462 : (r : ℝ) * L ≤ T := tof r (by linarith)
  have hFinrankEqTof_2 : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have hPowEqTof : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have hFinrankEqTof : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have hFinrankEqTof_4 : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * L ≤ T := tof (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) (by linarith)
  have algebraMapInProof_150 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right hd0Impl hL1Impl
  have t1 : 1 ≤ T := by linarith
  have hFinrankIdentity_70 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have powerSeries : 0 ≤ T := by linarith
  have hmarkedImpl : 100 * T ≤ H := by
    have : 100 * T = ((arithmeticInProof_18 (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have hFinrankEqBy_31 : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) hd0Impl
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have isIntegralInProof_187 : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have hFinrankEqLeMulOfOneLeLeft : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left powerSeries hd
  have hd1Impl : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have hFinrankEqMulNonneg_6 : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg hd0Impl H0
  have hFinrankEqMulNonneg_4 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg hd0Impl powerSeries
  have hla : varLocalHeight R.a ≤ H + 6 * T := by linarith
  have hlc : varLocalHeight R.c ≤ H + 6 * T := by linarith
  have hlb : varLocalHeight (R.c - R.a) ≤ H + 6 * T := by linarith
  have hMulEqLogIdentity : intLogHeight R.M₀ ≤ 2 * T := by rw [logIdentity_243 _ hM0Impl]; linarith
  have powMemS : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → intLogHeight (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := powLeMul_68 s r
    rw [logIdentity_243 _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have hMulBoundIdentity_7 : intLogHeight (R.mulBoundInProof ^ r) ≤ T := powMemS _ hsa lintInProof_6
  have hPowIdentity_304 : intLogHeight (R.constantCoeffEqAdd ^ r) ≤ T := powMemS _ hsbImpl lintInProof
  have existsIsUnitFactorial_2 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → intLogHeight s ≤ T := fun s hs h1 => by
    rw [logIdentity_243 _ hs]; linarith
  have hLint_3 : intLogHeight R.sumLeMul ≤ T := existsIsUnitFactorial_2 _ hna hSingleIdentity_21
  have hLint : intLogHeight R.nb ≤ T := existsIsUnitFactorial_2 _ hnb oneLeNorm
  have hLint_2 : intLogHeight R.notBallCountable ≤ T := existsIsUnitFactorial_2 _ hnc semiconjByMatrix
  have pm := arithmeticBound
  have hMulEqBy_188 : intLogHeight R.M₁ ≤ 5 * T := by
    unfold NumberFieldMvPolynomialRelInfinite.M₁
    have := pm (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb) R.notBallCountable
    have := pm (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul) R.nb
    have := pm (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r) R.sumLeMul
    have := pm (R.mulBoundInProof ^ r) (R.constantCoeffEqAdd ^ r)
    linarith
  have hIntValuationEqZeroLtIff : intLogHeight R.μ ≤ 7 * T := by
    unfold NumberFieldMvPolynomialRelInfinite.μ; have := pm R.M₀ R.M₁; linarith
  have zeroLocusGt : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
  have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
  have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = R.W * R.c₂ := R.polynomialEqMvPolynomial
  have mulBoundInProof_3 : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.mulBoundInProof_3
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hna) ha (by rw [singleIdentity, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hnb) hb (by rw [evalIdentity, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hnc) hc0 (by rw [polynomialEqMvPolynomial, h0, zero_mul])
  have hUBound : varLocalHeight R.U ≤ H + 7 * T := by
    have : varLocalHeight R.U ≤ varLocalHeight R.a + (r : ℝ) ^ 4 * L := hSingleIdentity_24 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have locFinrankCondition : varLocalHeight R.V ≤ H + 7 * T := by
    have : varLocalHeight R.V ≤ varLocalHeight (R.c - R.a) + (r : ℝ) ^ 4 * L := hTuple (fun j => ex r j) (fun j => le_rfl)
    linarith
  have liftInProof : varLocalHeight R.W ≤ H + 7 * T := by
    have : varLocalHeight R.W ≤ varLocalHeight R.c + (r : ℝ) ^ 4 * L := subgroupSubmoduleSubgroup (fun j => ex r j) (fun j => le_rfl)
    linarith
  have hLint_5 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * L) →
      varLocalHeight y ≤ H + 6 * T → varLocalHeight (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have lieSubalgebraLieSpan : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * L) →
      varLocalHeight y ≤ H + 6 * T → ∀ j, varLocalHeight (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact oneBound_378 r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have hPowEqBy_627 : varLocalHeight (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : normFinrank R.a / (finrank ℚ F : ℝ) ≤ varLocalHeight R.a := by
      rw [div_le_iff₀ (by linarith)]; have := hNormFinrankIdentity_5 R.a ha; linarith
    linarith
  have hPowEqBy_661 : varLocalHeight ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : normFinrank (R.c - R.a) / (finrank ℚ F : ℝ) ≤ varLocalHeight (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := hNormFinrankIdentity_5 _ hb; linarith
    linarith
  have xMemDetLog_2 : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) hr2Impl
    linarith
  have hCoeffGtEqBy : varLocalHeight (totalDegreeMul R LtImpl.coeffGt) ≤ H / r + 4 * T := by
    show varLocalHeight R.α ≤ _
    have h1 : varLocalHeight R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := xMemDetLog_2 (6 * T) (by linarith)
    linarith
  have hEquivPermEqBy_4 : varLocalHeight (totalDegreeMul R LtImpl.equivPerm_2) ≤ H / r + 4 * T := by
    show varLocalHeight R.β ≤ _
    have h1 : varLocalHeight (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := xMemDetLog_2 (6 * T) (by linarith)
    linarith
  have aEqZero_15 : varLocalHeight (totalDegreeMul R LtImpl.aevalEqCoeff) ≤ H + 18 * T := by
    have e : totalDegreeMul R LtImpl.aevalEqCoeff = ((R.μ * (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold NumberFieldMvPolynomialRelInfinite.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable)) * singleIdentity
    rw [e]
    have h1 := lmul ((R.μ * (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul)
    have := pm (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable) R.sumLeMul
    have := pm (R.constantCoeffEqAdd ^ r * R.nb) R.notBallCountable
    have := pm (R.constantCoeffEqAdd ^ r) R.nb
    linarith
  have mulMemMvPolynomial : varLocalHeight (totalDegreeMul R LtImpl.b0Impl) ≤ H + 18 * T := by
    have e : totalDegreeMul R LtImpl.b0Impl = ((R.μ * (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold NumberFieldMvPolynomialRelInfinite.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.mulBoundInProof : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable)) * evalIdentity
    rw [e]
    have h1 := lmul ((R.μ * (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable * R.nb)
    have := pm (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable) R.nb
    have := pm (R.mulBoundInProof ^ r * R.sumLeMul) R.notBallCountable
    have := pm (R.mulBoundInProof ^ r) R.sumLeMul
    linarith
  have hAddIdentity_370 : ∀ y : 𝓞 F, varLocalHeight y ≤ H + 6 * T → varLocalHeight ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have submoduleSubfield_3 : varLocalHeight (totalDegreeMul R LtImpl.a) ≤ H + 18 * T := hAddIdentity_370 _ hla
  have linearIndependentInProof_56 : varLocalHeight (totalDegreeMul R LtImpl.b) ≤ H + 18 * T := hAddIdentity_370 _ hlb
  have hLinearMapEqInfLeLeft : varLocalHeight (totalDegreeMul R LtImpl.c) ≤ H + 18 * T := hAddIdentity_370 _ hlc
  have lm : varLocalHeight (totalDegreeMul R LtImpl.m) ≤ 14 * T := by
    show varLocalHeight ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have triMem : varLocalHeight (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.sumLeMul : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * singleIdentity
    have h1 := lDvdF (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.sumLeMul : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left hUBound hd1Impl
    linarith
  have sizedSubring : varLocalHeight (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * evalIdentity
    have h1 := lDvdF (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left locFinrankCondition hd1Impl
    linarith
  have hFinrankEqBy_32 : varLocalHeight R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.notBallCountable : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * polynomialEqMvPolynomial
    have h1 := lDvdF R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.notBallCountable : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left liftInProof hd1Impl
    linarith
  have existsUnivFilter : varLocalHeight R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold NumberFieldMvPolynomialRelInfinite.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.constantCoeffEqAdd ^ r * R.nb) R.notBallCountable
    have := pm (R.constantCoeffEqAdd ^ r) R.nb
    linarith
  have lb1 : varLocalHeight R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold NumberFieldMvPolynomialRelInfinite.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.mulBoundInProof ^ r * R.sumLeMul) R.notBallCountable
    have := pm (R.mulBoundInProof ^ r) R.sumLeMul
    linarith
  have submoduleEqComap : varLocalHeight R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold NumberFieldMvPolynomialRelInfinite.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul) R.nb
    have := pm (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r) R.sumLeMul
    have := pm (R.mulBoundInProof ^ r) (R.constantCoeffEqAdd ^ r)
    linarith
  have hFinrankEqBy_36 : varLocalHeight R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc hd0Impl
    linarith only [hFinrankBound, h1, hFinrankEqTof_4, hFinrankEqLeMulOfOneLeLeft]
  have tendstoGtAtTop_10 : varLocalHeight R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination mulBoundInProof_3
    have h1 := lDvdF R.t₀ R.c hc0
    rw [e] at h1
    have h2 := andMono_3 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, negNeZeroPowIdentity] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (intLogHeight R.M₀) (varLocalHeight (R.s₀ * R.a)) ≤ intLogHeight R.M₀ + varLocalHeight (R.s₀ * R.a) :=
      max_le (by linarith [hLint_4 (R.s₀ * R.a)]) (by linarith [valueNonneg_15 R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc hd1Impl
    linarith
  have mvPolynomialEqRange : varLocalHeight (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := andMono_3 R.s₀ R.t₀
    have h2 : max (varLocalHeight R.s₀) (varLocalHeight R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) tendstoGtAtTop_10
    linarith
  have hAddEqBy_178 : varLocalHeight (totalDegreeMul R LtImpl.maxLeRange) ≤ 3 * H + 21 * T := by
    show varLocalHeight R.φ ≤ _
    unfold NumberFieldMvPolynomialRelInfinite.φ
    have h1 := hLint_5 R.arithmeticActionDistBound R.a hSingleIdentity_24 hla
    have h2 := hLint_5 R.ub (R.c - R.a) hTuple hlb
    have h3 := hLint_5 R.submoduleInProof_54 R.c subgroupSubmoduleSubgroup hlc
    have := lmul ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1))
    have := lmul (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have hFinrankEqBy_19 : varLocalHeight (totalDegreeMul R (LtImpl.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have hFinrankEqBy_44 : varLocalHeight (totalDegreeMul R (LtImpl.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have hFinrankEqBy_43 : varLocalHeight (totalDegreeMul R (LtImpl.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (varLocalHeight (R.t₀ * R.b₁ * R.a₁)) (varLocalHeight ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have hLint_6 := lieSubalgebraLieSpan R.arithmeticActionDistBound R.a hSingleIdentity_24 hla
  have lub := lieSubalgebraLieSpan R.ub (R.c - R.a) hTuple hlb
  have hSubmoduleIdentity_127 := lieSubalgebraLieSpan R.submoduleInProof_54 R.c subgroupSubmoduleSubgroup hlc
  have coeffCondition_100 : H / r ≤ H := div_le_self H0 (by linarith)
  have hFinrankEqMul : ((arithmeticInProof_18 (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans hCoeffGtEqBy (by linarith)
      · exact le_trans hEquivPermEqBy_4 (by linarith)
      · exact le_trans aEqZero_15 (by linarith)
      · exact le_trans mulMemMvPolynomial (by linarith)
      · exact le_trans submoduleSubfield_3 (by linarith)
      · exact le_trans linearIndependentInProof_56 (by linarith)
      · exact le_trans hLinearMapEqInfLeLeft (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (tendstoGtAtTop_10 : varLocalHeight (totalDegreeMul R LtImpl.s) ≤ _) (by linarith)
      · exact le_trans (mvPolynomialEqRange : varLocalHeight (totalDegreeMul R LtImpl.t) ≤ _) (by linarith)
      · exact le_trans hAddEqBy_178 (by linarith)
    · fin_cases i
      · exact le_trans hFinrankEqBy_19 (by linarith)
      · exact le_trans hFinrankEqBy_44 (by linarith)
      · exact le_trans hFinrankEqBy_43 (by linarith)
    · fin_cases v
      · exact le_trans (hLint_6 j : varLocalHeight (totalDegreeMul R (LtImpl.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : varLocalHeight (totalDegreeMul R (LtImpl.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (hSubmoduleIdentity_127 j : varLocalHeight (totalDegreeMul R (LtImpl.u 2 j)) ≤ _) (by linarith)
  · rw [hFinrankEqMul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [hFinrankEqMul]; linarith
  · rw [hFinrankEqMul]; linarith
  · rw [hFinrankEqMul]; linarith

end Arithmetic.F
