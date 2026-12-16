import P.NumberFieldHouses.SlopeTwoReduction.ExistsLift

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace FactorialOrderCondition_2

variable {F : Type} [Field F] [NumberField F]

variable {x : F} {θ : ℝ} {a b : 𝓞 F} {r : ℕ} {f : FrameTopSideSideData r} {S : Finset (HeightOneSpectrum (𝓞 F))}
  {m y : HeightOneSpectrum (𝓞 F) → ℕ}

theorem sumLeFinrank_2 (hB : ElimInrCondition x θ a b) {g : HeightOneSpectrum (𝓞 F) → ℕ}
    (hg : ∀ v ∈ S, g v ≤ 2 * valuationIdentity v (a * b * (a + b))) :
    ∑ v ∈ S, (g v : ℝ) * eNNRealLeMetric v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have habc := logLeMax_2 h0
  have hl1Impl := (Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F (a * b) (a + b)).1
  have hl2Impl := (Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F a b).1
  obtain ⟨la, lb, lc, -⟩ := hB.le
  calc ∑ v ∈ S, (g v : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S, 2 * ((valuationIdentity v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v) := by
        refine Finset.sum_le_sum fun v hvImpl => ?_
        have h7 : (g v : ℝ) ≤ 2 * (valuationIdentity v (a * b * (a + b)) : ℝ) := by exact_mod_cast hg v hvImpl
        nlinarith [hENNRealGt v]
    _ = 2 * ∑ v ∈ S, (valuationIdentity v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v := by rw [Finset.mul_sum]
    _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
        have := valuationIdentityLeLog h0 S
        nlinarith

theorem subEqSubmoduleSystem_2 (hP : NumberFieldIdealCondition) (hB : ElimInrCondition x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valuationIdentity v (![a, b, a + b] f.fieldIdentity) = valuationIdentity v (![b, a, a] f.fieldIdentity) + m v ∧
      SignIdentityWittVectorCondition f (m v) (multiplicityAsIdeal v) (y v)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ varLocalHeight π ≤ 7 * θ ∧ (∀ v ∈ S, valuationIdentity v π = y v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealInProof_15 F → π ∈ v.asIdeal ^ j := by
  have hθ := valueNonneg_50 hB
  obtain ⟨-, h0⟩ := hB.eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hByIdentity_16 := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).1
  choose ϖ hValueNeZero_16 hϖ using fun v : HeightOneSpectrum (𝓞 F) => asIdealEqIdeal v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : idealInProof_15 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have hIdealEqPosOfNeZero_2 : 0 ≤ Real.log (Ideal.absNorm (idealInProof_15 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * eNNRealLeMetric v + Real.log (Ideal.absNorm (idealInProof_15 F)) = W :=
    ⟨_, rfl⟩
  have hPolynomialGtAlgebraMap : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hENNRealGt v)) hIdealEqPosOfNeZero_2
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨z, hz0Impl, hCoeffMemS, hUnivIdentity_14, lastInProof_7⟩ := hP F S (fun v => ϖ v ^ y v) (fun v => y v + 1) (idealInProof_15 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  refine ⟨z, hz0Impl, ?_, fun v hvImpl => ?_, hUnivIdentity_14⟩
  ·
    have hcR := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).2.1
    have realInProof_32 : 0 ≤ W / finrank ℚ F := div_nonneg hPolynomialGtAlgebraMap hd.le
    have hBBound_8 : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) := fun w => by
      simpa [map_one] using lastInProof_7 w
    have h1 := logBound_46 (by nlinarith [Real.one_le_exp realInProof_32]) hBBound_8
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp] at h1
    have hsum : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
      have habc := logLeMax_2 h0
      have hl1Impl := (Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F (a * b) (a + b)).1
      have hl2Impl := (Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F a b).1
      obtain ⟨la, lb, lc, -⟩ := hB.le
      calc ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S, 2 * ((valuationIdentity v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v) := by
            refine Finset.sum_le_sum fun v hvImpl => ?_
            obtain ⟨hmem, hm, -, -, hymImpl, -⟩ := hS v hvImpl
            obtain ⟨-, -, -, -, hfsImpl⟩ := addNeHeightOneSpectrum hB f.fieldIdentity
            have h3 := mulLeValuationIdentity hB v
            have h4 : 1 ≤ valuationIdentity v (a * b * (a + b)) := (orderIffIdeal v h0 1).1 (by rwa [pow_one])
            have h5 := hfsImpl v
            have h6Impl : y v + 1 ≤ 2 * valuationIdentity v (a * b * (a + b)) := by
              rcases le_max_iff.1 hymImpl with h | h <;> omega
            have h7 : ((y v + 1 : ℕ) : ℝ) ≤ 2 * (valuationIdentity v (a * b * (a + b)) : ℝ) := by exact_mod_cast h6Impl
            nlinarith [hENNRealGt v]
        _ = 2 * ∑ v ∈ S, (valuationIdentity v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v := by rw [Finset.mul_sum]
        _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
            have := valuationIdentityLeLog h0 S
            nlinarith
    have differentiableOnEqExp := logLeFinrank_11 (F := F)
    have hWleImpl : W / finrank ℚ F ≤ 6 * θ + 2 * cfInProof F := by
      rw [div_le_iff₀ hd, ← hW]
      nlinarith
    have hLogIdentity_234 : Real.log (finrankExp F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
      unfold finrankExp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        Real.log_pow]
      push_cast
      ring
    have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have h6Impl : Real.log 3 + Real.log 2 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hfsImpl := hB.le.2.2.2
    unfold logFinrank_4 at hfsImpl
    push_cast at hfsImpl
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  ·
    have hc : ϖ v ^ y v ≠ 0 := pow_ne_zero _ (hValueNeZero_16 v)
    have ho : valuationIdentity v (ϖ v ^ y v) = y v := by rw [orderIdentity_3 v (hValueNeZero_16 v), hϖ v, mul_one]
    have := valuationIdentityEqK v hc (by rw [ho]; exact hCoeffMemS v hvImpl)
    rw [this.2, ho]

theorem logBound_8 (hP : NumberFieldIdealCondition) (hB : ElimInrCondition x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valuationIdentity v (![a, b, a + b] f.fieldIdentity) = valuationIdentity v (![b, a, a] f.fieldIdentity) + m v ∧
      SignIdentityWittVectorCondition f (m v) (multiplicityAsIdeal v) (y v)) (hs : f.shift = true) :
    ∃ A : 𝓞 F, ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity ≠ 0 ∧
      varLocalHeight (![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity) ≤ 8 * θ ∧ varLocalHeight A ≤ 7 * θ ∧
      (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealInProof_15 F → A ∈ v.asIdeal ^ j) ∧
      ∀ v ∈ S, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ multiplicityAsIdeal v ∧ 0 < N ∧
          A - z ^ N ∈ v.asIdeal ^ (multiplicityAsIdeal v + 1)) ∧
        valuationIdentity v (![b, a, a] f.fieldIdentity) + 1 ≤ valuationIdentity v (![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity) ∧
        valuationIdentity v (![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity) ≤ valuationIdentity v (![b, a, a] f.fieldIdentity) + multiplicityAsIdeal v + 1 := by
  have hθ := valueNonneg_50 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨hAlgebraMapNeZero, hValueNeZero_41, hPosLog_2, hFieldIdentity_13, -⟩ := addNeHeightOneSpectrum hB f.fieldIdentity
  rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, hv0Impl⟩
  · subst hS0
    refine ⟨0, by rwa [zero_mul, sub_zero], by rw [zero_mul, sub_zero]; linarith, by rw [valueEqZero_33]; linarith,
      fun v _ j _ => Submodule.zero_mem _, fun v hvImpl => by simp at hvImpl⟩
  have hloc : ∀ v ∈ S, valuationIdentity v (![a, b, a + b] f.fieldIdentity) = valuationIdentity v (![b, a, a] f.fieldIdentity) := fun v hvImpl => by
    obtain ⟨-, hm, -, -, -, hsh⟩ := hS v hvImpl
    simp only [hs, if_true] at hsh
    rw [hm, hsh.1, add_zero]
  have hex : ∀ v ∈ S, ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ multiplicityAsIdeal v ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (multiplicityAsIdeal v + 1)) ∧ ![a, b, a + b] f.fieldIdentity - c * ![b, a, a] f.fieldIdentity ≠ 0 ∧
      valuationIdentity v (![b, a, a] f.fieldIdentity) + 1 ≤ valuationIdentity v (![a, b, a + b] f.fieldIdentity - c * ![b, a, a] f.fieldIdentity) ∧
      valuationIdentity v (![a, b, a + b] f.fieldIdentity - c * ![b, a, a] f.fieldIdentity) ≤ valuationIdentity v (![b, a, a] f.fieldIdentity) + multiplicityAsIdeal v + 1 :=
    fun v hvImpl => asIdealNeValuationIdentity v (multiplicityAsIdeal v) hAlgebraMapNeZero hValueNeZero_41 (hloc v hvImpl)
  choose! c absNormEqZeroIff hcneImpl hc1 hc2Impl using hex
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hByIdentity_16 := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).1
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : idealInProof_15 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have hIdealEqPosOfNeZero_2 : 0 ≤ Real.log (Ideal.absNorm (idealInProof_15 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((multiplicityAsIdeal v + 2 : ℕ) : ℝ) * eNNRealLeMetric v +
      Real.log (Ideal.absNorm (idealInProof_15 F)) = W := ⟨_, rfl⟩
  have hPolynomialGtAlgebraMap : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hENNRealGt v)) hIdealEqPosOfNeZero_2
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨A, -, hASImpl, hIdeal_10, hInfMatrixDistinct⟩ := hP F S c (fun v => multiplicityAsIdeal v + 2) (idealInProof_15 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  have hordImpl : ∀ v ∈ S, ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity ≠ 0 ∧
      valuationIdentity v (![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity) =
        valuationIdentity v (![a, b, a + b] f.fieldIdentity - c v * ![b, a, a] f.fieldIdentity) := fun v hvImpl => by
    refine valuationIdentityEqK v (hcneImpl v hvImpl) ?_
    have h1 : -((A - c v) * ![b, a, a] f.fieldIdentity) ∈ v.asIdeal ^ (multiplicityAsIdeal v + 2 + valuationIdentity v (![b, a, a] f.fieldIdentity)) := by
      rw [Ideal.neg_mem_iff, pow_add]
      exact Ideal.mul_mem_mul (hASImpl v hvImpl) ((orderIffIdeal v hValueNeZero_41 _).2 le_rfl)
    rw [show ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity - (![a, b, a + b] f.fieldIdentity - c v * ![b, a, a] f.fieldIdentity) =
      -((A - c v) * ![b, a, a] f.fieldIdentity) by ring]
    exact Ideal.pow_le_pow_right (by have := hc2Impl v hvImpl; omega) h1
  have hcR := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).2.1
  have realInProof_32 : 0 ≤ W / finrank ℚ F := div_nonneg hPolynomialGtAlgebraMap hd.le
  have hBBound_8 : ∀ w : InfinitePlace F, w (A : F) ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) := fun w => by
    simpa [map_one] using hInfMatrixDistinct w
  have h1 := logBound_46 (by nlinarith [Real.one_le_exp realInProof_32]) hBBound_8
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp] at h1
  have hsum := sumLeFinrank_2 (S := S) hB (g := fun v => multiplicityAsIdeal v + 2) fun v hvImpl => by
    have h3 := mulLeValuationIdentity hB v
    have h4 : 1 ≤ valuationIdentity v (a * b * (a + b)) := (orderIffIdeal v h0 1).1 (by rw [pow_one]; exact (hS v hvImpl).1)
    omega
  beta_reduce at hsum
  have differentiableOnEqExp := logLeFinrank_11 (F := F)
  have hWleImpl : W / finrank ℚ F ≤ 6 * θ + 2 * cfInProof F := by
    rw [div_le_iff₀ hd, ← hW]
    nlinarith
  have hLogIdentity_234 : Real.log (finrankExp F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
    unfold finrankExp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h6Impl : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hfsImpl := hB.le.2.2.2
  unfold logFinrank_4 at hfsImpl
  push_cast at hfsImpl
  have hPowLeA_2 : varLocalHeight A ≤ 6 * θ + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * cfInProof F) := by
    linarith
  have finsuppSingle_53 : Real.log 2 + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * cfInProof F) ≤ θ := by
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have realInProof_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨A, (hordImpl v0 hv0Impl).1, ?_, by linarith, hIdeal_10, fun v hvImpl => ⟨?_, ?_, ?_⟩⟩
  · have h7 := logBound_89 (![a, b, a + b] f.fieldIdentity) (A * ![b, a, a] f.fieldIdentity)
    have h8Impl := (Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F A (![b, a, a] f.fieldIdentity)).1
    have h9Impl := max_le_iff.2 (⟨by linarith, by linarith⟩ : varLocalHeight (![a, b, a + b] f.fieldIdentity) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * cfInProof F) ∧
      varLocalHeight (A * ![b, a, a] f.fieldIdentity) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * cfInProof F))
    linarith
  · obtain ⟨z, N, hN, inlInr, hz⟩ := absNormEqZeroIff v hvImpl
    refine ⟨z, N, hN, inlInr, ?_⟩
    rw [show A - z ^ N = (A - c v) + (c v - z ^ N) by ring]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (hASImpl v hvImpl)) hz
  · rw [(hordImpl v hvImpl).2]
    exact hc1 v hvImpl
  · rw [(hordImpl v hvImpl).2]
    exact hc2Impl v hvImpl


theorem powStrictBound_28 (hP : NumberFieldIdealCondition) (hB : ElimInrCondition x θ a b) (hS1 : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal)
    {π L : 𝓞 F} (hπ : π ≠ 0) (hL0Impl : L ≠ 0)
    (hMulBound_43 : varLocalHeight π ≤ 7 * θ) (linearMapFstAdd : varLocalHeight L ≤ 8 * θ)
    (hordImpl : ∀ v ∈ S, valuationIdentity v (![b, a, a] f.fieldIdentity) + f.k * valuationIdentity v π ≤ valuationIdentity v L) :
    ∃ n E : 𝓞 F, n ≠ 0 ∧ E ≠ 0 ∧ n * L = π ^ f.k * (E * ![b, a, a] f.fieldIdentity) ∧
      varLocalHeight n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ varLocalHeight E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧
      (∀ v ∈ S, valuationIdentity v n = multiplicityAsIdeal v + 1) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealInProof_15 F → n ∈ v.asIdeal ^ j ∧ E ∈ v.asIdeal ^ j := by
  have hθ := valueNonneg_50 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨-, hValueNeZero_41, -, hFieldIdentity_13, -⟩ := addNeHeightOneSpectrum hB f.fieldIdentity
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hByIdentity_16 := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).1
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q, π ^ f.k * ![b, a, a] f.fieldIdentity = Q := ⟨_, rfl⟩
  have hAevalGtElim : Q ≠ 0 := hQEqAdd ▸ mul_ne_zero (pow_ne_zero _ hπ) hValueNeZero_41
  have logInProof_156 : varLocalHeight Q ≤ (7 * f.k + 1) * θ := by
    have h1 := (Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F (π ^ f.k) (![b, a, a] f.fieldIdentity)).1
    have h2 := powLeMul π f.k
    have h3 : (f.k : ℝ) * varLocalHeight π ≤ f.k * (7 * θ) := mul_le_mul_of_nonneg_left hMulBound_43 (by positivity)
    rw [← hQEqAdd]
    nlinarith
  choose ϖ hValueNeZero_16 hϖ using fun v : HeightOneSpectrum (𝓞 F) => asIdealEqIdeal v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hderivLift : idealInProof_15 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hQs : Ideal.span {Q} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {Q} * idealInProof_15 F ≠ ⊥ := mul_ne_zero hQs hderivLift
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((multiplicityAsIdeal v + 2 : ℕ) : ℝ) * eNNRealLeMetric v +
      Real.log (Ideal.absNorm (Ideal.span {Q} * idealInProof_15 F)) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) = W := ⟨_, rfl⟩
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨n, hn0Impl, hnS, hExpIdentity_24, hlistInProof⟩ := hP F S (fun v => ϖ v ^ (multiplicityAsIdeal v + 1)) (fun v => multiplicityAsIdeal v + 2)
    (Ideal.span {Q} * idealInProof_15 F) ((L : F) / Q) (W / finrank ℚ F) hI (by rw [hν, ← hW])
  have hon : ∀ v ∈ S, valuationIdentity v n = multiplicityAsIdeal v + 1 := fun v hvImpl => by
    have hc : ϖ v ^ (multiplicityAsIdeal v + 1) ≠ 0 := pow_ne_zero _ (hValueNeZero_16 v)
    have ho : valuationIdentity v (ϖ v ^ (multiplicityAsIdeal v + 1)) = multiplicityAsIdeal v + 1 := by rw [orderIdentity_3 v (hValueNeZero_16 v), hϖ v, mul_one]
    have := valuationIdentityEqK v hc (by rw [ho]; exact hnS v hvImpl)
    rw [this.2, ho]
  have hValuationIdentityIdentity_49 : ∀ v, valuationIdentity v Q = f.k * valuationIdentity v π + valuationIdentity v (![b, a, a] f.fieldIdentity) := fun v => by
    rw [← hQEqAdd, orderIdentity_2 v (pow_ne_zero _ hπ) hValueNeZero_41, orderIdentity_3 v hπ]
  have hNLeQ : ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealInProof_15 F → n ∈ v.asIdeal ^ (valuationIdentity v Q + j) := fun v hvImpl j hj =>
    hExpIdentity_24 v hvImpl _ (by rw [pow_add]; exact mul_dvd_mul (pow_multiplicity_dvd _ _) hj)
  have hdivImpl : Q ∣ n * L := xDvdZ hAevalGtElim (mul_ne_zero hn0Impl hL0Impl) fun v => by
    rw [orderIdentity_2 v hn0Impl hL0Impl]
    by_cases hvImpl : v ∈ S
    · rw [hValuationIdentityIdentity_49 v, hon v hvImpl]
      have := hordImpl v hvImpl
      omega
    · have := (orderIffIdeal v hn0Impl _).1 (hNLeQ v hvImpl 0 (by simp))
      omega
  obtain ⟨E, hE⟩ := hdivImpl
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero hn0Impl hL0Impl hE
  have hEF : ((E : 𝓞 F) : F) = (n : F) * ((L : F) / Q) := by
    have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hAevalGtElim
    have := congrArg (fun t : 𝓞 F => (t : F)) hE
    simp only [map_mul] at this
    rw [mul_div_assoc', eq_div_iff hQF]
    linear_combination -this
  have hcR := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).2.1
  have hPolynomialGtAlgebraMap : 0 ≤ W := by
    rw [← hW]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hENNRealGt v))
      (Real.log_nonneg ?_)) (Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.posLog_nonneg))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI)
  have hWleImpl : W / finrank ℚ F ≤ (7 * f.k + 15) * θ + 2 * cfInProof F := by
    have h1 := sumLeFinrank_2 (S := S) hB (g := fun v => multiplicityAsIdeal v + 2) fun v hvImpl => by
      have h3 := mulLeValuationIdentity hB v
      have h4 : 1 ≤ valuationIdentity v (a * b * (a + b)) := (orderIffIdeal v h0 1).1 (by rw [pow_one]; exact hS1 v hvImpl)
      omega
    beta_reduce at h1
    have h2 := infinitePlaceLeFinrank_6 (L := L) hAevalGtElim
    have h3 := logLeFinrank_11 (F := F)
    have idealAbsNorm_17 : 0 < Ideal.absNorm (Ideal.span {Q}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have hNlt : 0 < Ideal.absNorm (idealInProof_15 F) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h5 : (finrank ℚ F : ℝ) * (varLocalHeight L + varLocalHeight Q) ≤ finrank ℚ F * ((7 * f.k + 9) * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [div_le_iff₀ hd, ← hW, map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have realInProof_32 : 0 ≤ W / finrank ℚ F := div_nonneg hPolynomialGtAlgebraMap hd.le
  have heightLeFinrank : ∀ w : InfinitePlace F, w (n : F) ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) ∧
      w (E : F) ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) := fun w => by
    have h := hlistInProof w
    have hw0 : 0 ≤ w (n : F) := apply_nonneg w _
    have hm1 := le_max_left 1 (w ((L : F) / Q))
    have hm2Impl := le_max_right 1 (w ((L : F) / Q))
    constructor
    · nlinarith
    · rw [hEF, map_mul]
      nlinarith
  have hcR := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).2.1
  have hLogIdentity_234 : Real.log (finrankExp F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
    unfold finrankExp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h6Impl : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hfsImpl := hB.le.2.2.2
  unfold logFinrank_4 at hfsImpl
  push_cast at hfsImpl
  have hAlgebraMapEqBy_15 : 0 ≤ (f.k : ℝ) * θ := by positivity
  have hB1 : 1 ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) := by nlinarith [Real.one_le_exp realInProof_32]
  have hLogIdentity_5 : Real.log (3 * finrankExp F * Real.exp (W / finrank ℚ F)) =
      Real.log 3 + Real.log (finrankExp F) + W / finrank ℚ F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have hsn := logBound_46 hB1 fun w => (heightLeFinrank w).1
  have insertInProof_7 := logBound_46 hB1 fun w => (heightLeFinrank w).2
  rw [hLogIdentity_5] at hsn insertInProof_7
  refine ⟨n, E, hn0Impl, hE0, by rw [hE, ← hQEqAdd]; ring, ?_, ?_, hon, fun v hvImpl j hj => ⟨?_, ?_⟩⟩
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (hNLeQ v hvImpl j hj)
  · have h1 := (orderIffIdeal v hn0Impl _).1 (hNLeQ v hvImpl j hj)
    have h2 := congrArg (valuationIdentity v) hE
    rw [orderIdentity_2 v hn0Impl hL0Impl, orderIdentity_2 v hAevalGtElim hE0] at h2
    exact (orderIffIdeal v hE0 _).2 (by omega)


theorem zModIdentity_25 (hR : ArithmeticAllDegreesFormCondition_7) (hT : KaehlerDifferentialCondition) (hL : NumberFieldHeightOneSpectrum_11) (hP : NumberFieldIdealCondition) {x : F} {θ : ℝ}
    {a b : 𝓞 F} {r : ℕ} {f : FrameTopSideSideData r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
    (hB : ElimInrCondition x θ a b) (hf : f.isLeft)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valuationIdentity v (![a, b, a + b] f.fieldIdentity) = valuationIdentity v (![b, a, a] f.fieldIdentity) + m v ∧
      SignIdentityWittVectorCondition f (m v) (multiplicityAsIdeal v) (y v)) :
    ∃ π A n E L : 𝓞 F, π ≠ 0 ∧ n ≠ 0 ∧ E ≠ 0 ∧ L ≠ 0 ∧
      L = (if f.shift then ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity else ![a, b, a + b] f.fieldIdentity) ∧
      (f.shift = false → A = 0) ∧ n * L = π ^ f.k * (E * ![b, a, a] f.fieldIdentity) ∧
      varLocalHeight π ≤ 7 * θ ∧ varLocalHeight E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ varLocalHeight n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ varLocalHeight A ≤ 7 * θ ∧
      varLocalHeight L ≤ ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧
      RedBaseCondition 2 (π ^ f.e) ∧ RedBaseCondition 2 E ∧ RedBaseCondition 2 n ∧ RedBaseCondition 2 A ∧
      ∀ v ∈ S, valuationIdentity v π = y v ∧ valuationIdentity v n = multiplicityAsIdeal v + 1 ∧
        (f.shift = true → valuationIdentity v (![b, a, a] f.fieldIdentity) + 1 ≤ valuationIdentity v L ∧
          valuationIdentity v L ≤ valuationIdentity v (![b, a, a] f.fieldIdentity) + multiplicityAsIdeal v + 1) := by
  have hθ := valueNonneg_50 hB
  obtain ⟨hAlgebraMapNeZero, hValueNeZero_41, hPosLog_2, hFieldIdentity_13, -⟩ := addNeHeightOneSpectrum hB f.fieldIdentity
  obtain ⟨π, hπ, hMulBound_43, hAbsNormEqZeroIff_2, hAbsNormEqZeroIff_3⟩ := subEqSubmoduleSystem_2 hP hB hS
  obtain ⟨A, hA0Impl, hIndexNeSubgroup, linearMapFstAdd, sAImpl, specInProof, basisInProof_18⟩ : ∃ A : 𝓞 F, (f.shift = false → A = 0) ∧
      (if f.shift then ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity else ![a, b, a + b] f.fieldIdentity) ≠ 0 ∧
      varLocalHeight (if f.shift then ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity else ![a, b, a + b] f.fieldIdentity) ≤
        ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ varLocalHeight A ≤ 7 * θ ∧ RedBaseCondition 2 A ∧
      ∀ v ∈ S, f.shift = true → valuationIdentity v (![b, a, a] f.fieldIdentity) + 1 ≤
          valuationIdentity v (if f.shift then ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity else ![a, b, a + b] f.fieldIdentity) ∧
        valuationIdentity v (if f.shift then ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity else ![a, b, a + b] f.fieldIdentity) ≤
          valuationIdentity v (![b, a, a] f.fieldIdentity) + multiplicityAsIdeal v + 1 := by
    cases hs : f.shift
    · refine ⟨0, fun _ => rfl, by simpa using hAlgebraMapNeZero, by simpa using hPosLog_2, by rw [valueEqZero_33]; linarith,
        by simpa using (hR (𝓞 F) 2).1 0, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := logBound_8 hP hB hS hs
      refine ⟨A, fun h => absurd h (by simp), by simpa using h1, by simpa using h2, h3, ?_,
        fun v hvImpl _ => by simpa using (h5 v hvImpl).2⟩
      refine differentIdealInProof hT hL A fun v e hd _ => ?_
      by_cases hvImpl : v ∈ S
      · obtain ⟨z, N, hN, inlInr, hz⟩ := (h5 v hvImpl).1
        have he := eLeAdd_3 v e hd
        exact ⟨z, N, Ideal.pow_le_pow_right (by omega) hN, inlInr, Ideal.pow_le_pow_right he hz⟩
      · obtain ⟨N, hN, inlInr⟩ := asIdealLtN v (e - 1)
        exact ⟨0, N, hN, inlInr, by rw [zero_pow inlInr.ne', sub_zero]; exact h4 v hvImpl e hd⟩
  have hordS : ∀ v ∈ S, valuationIdentity v (![b, a, a] f.fieldIdentity) + f.k * valuationIdentity v π ≤
      valuationIdentity v (if f.shift then ![a, b, a + b] f.fieldIdentity - A * ![b, a, a] f.fieldIdentity else ![a, b, a + b] f.fieldIdentity) := by
    intro v hvImpl
    obtain ⟨-, hm, -, -, -, hsh⟩ := hS v hvImpl
    rw [hAbsNormEqZeroIff_2 v hvImpl]
    cases hs : f.shift
    · simp only [hs, Bool.false_eq_true, if_false] at hsh ⊢
      rw [hm]
      generalize f.k * y v = Q at hsh ⊢
      omega
    · simp only [hs, if_true] at hsh
      obtain ⟨-, -, hk, hy⟩ := hsh
      rw [hk, hy]
      have := (basisInProof_18 v hvImpl hs).1
      simp only [hs, if_true] at this ⊢
      omega
  have h8Impl : ((if f.shift then 8 else 1 : ℕ) : ℝ) ≤ 8 := by split_ifs <;> norm_num
  obtain ⟨n, E, hn, hE, hrel, isUnitEqMul, toNNRealInProof, on, hToNNReal_21⟩ :=
    powStrictBound_28 hP hB (fun v hvImpl => (hS v hvImpl).1) hπ hIndexNeSubgroup hMulBound_43 (le_trans linearMapFstAdd (mul_le_mul_of_nonneg_right h8Impl hθ)) hordS
  have he1 := valuePos_160 f
  refine ⟨π, A, n, E, _, hπ, hn, hE, hIndexNeSubgroup, rfl, hA0Impl, hrel, hMulBound_43, toNNRealInProof, isUnitEqMul, sAImpl, linearMapFstAdd, ?_, ?_, ?_, specInProof,
    fun v hvImpl => ⟨hAbsNormEqZeroIff_2 v hvImpl, on v hvImpl, basisInProof_18 v hvImpl⟩⟩
  · refine idealAbsNorm_9 hT hL _ fun v e hd _ => ?_
    by_cases hvImpl : v ∈ S
    · have he := eLeAdd_3 v e hd
      obtain ⟨-, -, -, hValueNonneg_46, -⟩ := hS v hvImpl
      refine (orderIffIdeal v (pow_ne_zero _ hπ) e).2 ?_
      rw [orderIdentity_3 v hπ, hAbsNormEqZeroIff_2 v hvImpl]
      omega
    · exact Ideal.pow_mem_of_mem _ (hAbsNormEqZeroIff_3 v hvImpl e hd) _ he1
  · refine idealAbsNorm_9 hT hL _ fun v e hd _ => ?_
    by_cases hvImpl : v ∈ S
    · have he := eLeAdd_3 v e hd
      have h1 := hordS v hvImpl
      have h2 := congrArg (valuationIdentity v) hrel
      rw [orderIdentity_2 v hn hIndexNeSubgroup, orderIdentity_2 v (pow_ne_zero _ hπ) (mul_ne_zero hE hValueNeZero_41), orderIdentity_3 v hπ,
        orderIdentity_2 v hE hValueNeZero_41, on v hvImpl] at h2
      refine (orderIffIdeal v hE e).2 ?_
      generalize f.k * valuationIdentity v π = Q at h1 h2
      omega
    · exact (hToNNReal_21 v hvImpl e hd).2
  · refine idealAbsNorm_9 hT hL _ fun v e hd _ => ?_
    by_cases hvImpl : v ∈ S
    · have he := eLeAdd_3 v e hd
      refine (orderIffIdeal v hn e).2 ?_
      rw [on v hvImpl]
      exact he
    · exact (hToNNReal_21 v hvImpl e hd).1

end FactorialOrderCondition_2

end Arithmetic.Flat.SlopeTwoReduction
