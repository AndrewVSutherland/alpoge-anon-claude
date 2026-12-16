module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DifferentiableOnEqPrimes
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DifferentiableOnEqExp
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.CardIdealEqFinrank
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.AtTopPos
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.Prime
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ExistsDifferentiableOn
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DifferentiableOnDeriv

@[expose] public section

namespace ZeroFreeHalfPlane

open Complex LSeries NumberField

open scoped Classical in
theorem zeroFree_regularizedZeta_of_frobeniusWeightBounds (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → WeightedPrimeSumBound (frobeniusWeight L) (identityFrobeniusPrimes L) δ) :
    HasZeroFreeRegularizedZetaContinuation K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set rangeInProof_4 : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have hRangeIdentity_37 : rangeInProof_4.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [rangeInProof_4])
  have hm0 : 0 < m := Nat.card_pos
  have hn0Impl : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  obtain ⟨hAddNonneg, hHP, -⟩ := primeConditionPrimeDiscr L
  have hLogIdentity_54 : ∀ p, ∑ c ∈ rangeInProof_4, frobeniusWeight L c p ≤ 1 := fun p =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ rangeInProof_4)
      fun c _ _ => hAddNonneg c p).trans (hHP p)
  have hPrimeDiscrIdentity : ∀ c p, frobeniusWeight L c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c _ => hAddNonneg c p) (Finset.mem_univ c)).trans (hHP p)
  set D : ℕ := (discr L).natAbs
  have hD0 : D ≠ 0 := by simp [D, discr_ne_zero]
  set S : Finset ℕ := Finset.range (D + 1)
  set r : ℕ → ℝ := fun p => (countPrimeIdealsOfNorm K p : ℝ) with hr
  have hcountImpl : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ rangeInProof_4, frobeniusWeight L c p := by
    intro p hp hpD
    exact cardIdealEqFinrank_2 L K hp (fun hd => hpD (Int.natCast_dvd.1 hd))
  have hoff : ∀ p ∉ S, p.Prime → r p - n / m * ∑ c ∈ rangeInProof_4, frobeniusWeight L c p = 0 := by
    intro p hpS hp
    have hpD : ¬ p ∣ D := fun hd => hpS (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd)))
    rw [hcountImpl p hp hpD, sub_self]
  set submoduleZMod_8 : ℕ → ℂ := primeInProof_8 fun p => (countPrimeIdealsOfNorm K p : ℂ) with hfK
  set a : (L ≃ₐ[ℚ] L) → ℕ → ℂ := fun c => primeInProof_8 fun p => (frobeniusWeight L c p : ℂ) with ha
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ rangeInProof_4, frobeniusWeight L c p : ℝ) : ℂ) with hg
  have hgSImpl : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hoff p hpS hp, ofReal_zero]
  have depGt_2 : ∀ p, p.Prime → ‖(countPrimeIdealsOfNorm K p : ℂ)‖ ≤ n + ∑ q ∈ S, r q := by
    intro p hp
    rw [norm_natCast]
    change r p ≤ _
    have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
    by_cases hpD : p ∣ D
    · have hpS : p ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hpD))
      have := Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) hpS
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [hcountImpl p hp hpD]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) hm1
      have := mul_le_mul_of_nonneg_left (hLogIdentity_54 p) (div_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg m))
      linarith
  have hab : ∀ c p, p.Prime → ‖(frobeniusWeight L c p : ℂ)‖ ≤ 1 := fun c p _ => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (hAddNonneg c p)]
    exact hPrimeDiscrIdentity c p
  have hsplit : logMul submoduleZMod_8 = (n / m : ℂ) • (∑ c ∈ rangeInProof_4, logMul (a c)) + logMul (primeInProof_8 g) := by
    funext k
    simp only [logMul, hfK, ha, hg, primeInProof_8, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    split_ifs with hk
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  have hLogEqLogLeLog_12 : logMul (primeInProof_8 g) = primeInProof_8 fun p => log p * g p := by
    funext k
    simp only [logMul, primeInProof_8]
    split_ifs <;> simp
  have hLogEqMulZero : ∀ p ∉ S, p.Prime → log p * g p = 0 := fun p hpS hp => by rw [hgSImpl p hpS hp, mul_zero]
  have hE : Differentiable ℂ (LSeries (logMul (primeInProof_8 g))) := by
    rw [hLogEqLogLeLog_12]
    exact differentiableLSeries hLogEqMulZero
  have hQ := finrankFinrankPos_21 L
  have hLogMul := primeConditionPrimeDiscr L
  have hcont : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧
        ∀ w : ℂ, 1 < w.re → G w = LSeries (logMul submoduleZMod_8) w - 1 / (w - 1) := by
    intro δ hδ hLe_2
    choose u hud hu using fun c =>
      differentiableOnEqPrimes hLogMul hQ hδ hLe_2.le (h δ hδ hLe_2) c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ rangeInProof_4, u c w + LSeries (logMul (primeInProof_8 g)) w, ?_, ?_⟩
    · exact ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hE.differentiableOn
    · intro w hw
      have hsa : ∀ c, LSeriesSummable (logMul (a c)) w := fun c =>
        lSeriesSummableLogMul (hab c) hw
      have hsg : LSeriesSummable (logMul (primeInProof_8 g)) w :=
        lSeriesSummableLogMul (normLeSum_6 hgSImpl) hw
      have huc : ∀ c, LSeries (logMul (a c)) w = u c w + 1 / (n : ℂ) / (w - 1) := fun c => by
        have e1 := primesEqLSeries (fun k => (frobeniusWeight L c k * Real.log k : ℂ)) w
        have e2 := logMulEqPrime (frobeniusWeight L c)
        rw [hu c w hw, hcard, e1, show a c = primeInProof_8 fun k => (frobeniusWeight L c k : ℂ) from rfl, e2]
        ring
      rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) hsg, LSeries_smul,
        LSeries_sum fun c _ => hsa c]
      simp only [huc, Finset.sum_add_distrib, Finset.sum_const, hRangeIdentity_37, nsmul_eq_mul]
      have hw1 : w - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0Impl.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
      ring
  obtain ⟨G, differentiableAtInProof_33, errInProof_15⟩ := existsDifferentiableOn hcont
  obtain ⟨listHeightLog, hNatDegreeEqPolynomial, hζ⟩ := differentiableOnEqExp_2 K
  have habs : abscissaOfAbsConv submoduleZMod_8 ≤ 1 := abscissaOfAbsConvLeOne depGt_2
  refine differentiableOnDeriv K (P := LSeries submoduleZMod_8) (h := listHeightLog) (G := G) hNatDegreeEqPolynomial differentiableAtInProof_33
    (fun w hw => ?_) (fun w hw => ?_)
  · have hd := LSeries_hasDerivAt (f := submoduleZMod_8) (s := w) (habs.trans_lt (by exact_mod_cast hw))
    convert hd using 1
    rw [errInProof_15 w hw]
    ring
  · have e3Impl := primesEqLSeries (fun k => (countPrimeIdealsOfNorm K k : ℂ)) w
    rw [hζ w hw, e3Impl]

end ZeroFreeHalfPlane
