module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module IsDedekindDomain

section HyperbolicUniformPointsCondition

variable {K : Type} [Field K] [NumberField K]

private lemma logHeightLeFinrank_29 (n : ℕ) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn : ((n : ℕ) : K) = ∑ _i ∈ Finset.range n, (1 : K) := by simp
  rw [hn]
  refine (logHeight₁_sum_le _ _).trans ?_
  simp [logHeight₁_one, totalWeight_eq_finrank]

private lemma logHeightLeFinrank_6 (c : ℤ) :
    logHeight₁ (c : K) ≤ finrank ℚ K * Real.log c.natAbs := by
  rcases Int.natAbs_eq c with h | h <;> rw [h] <;>
    simpa using logHeightLeFinrank_29 (K := K) c.natAbs

private lemma logBound_224 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma logHeightLeTotalWeight_2 (c : ℚ) :
    logHeight₁ (c : K) ≤ 2 * finrank ℚ K * logHeight₁ c := by
  have hc : (c : K) = (c.num : K) * ((c.den : ℤ) : K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  rw [hc]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h1 := logHeightLeFinrank_6 (K := K) c.num
  have h2 := logHeightLeFinrank_6 (K := K) (c.den : ℤ)
  have hm := Rat.logHeight₁_eq_log_max c
  have hnum : Real.log (c.num.natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm]; exact logBound_224 (le_max_left _ _)
  have hden : Real.log ((c.den : ℤ).natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm, Int.natAbs_natCast]; exact logBound_224 (le_max_right _ _)
  have hw : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnum hw, mul_le_mul_of_nonneg_left hden hw]

private lemma logHeightLeFinrank_7 (p : Polynomial ℚ) (θ : K) :
    logHeight₁ (Polynomial.aeval θ p) ≤ finrank ℚ K * Real.log (p.natDegree + 1) +
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (2 * finrank ℚ K * logHeight₁ (p.coeff i) + i * logHeight₁ θ) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr with i hi
  rw [Algebra.smul_def, eq_ratCast]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow]
  gcongr
  exact logHeightLeTotalWeight_2 _

private lemma logHeightLeFinrank_18 {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (x : ι → K)
    (B : ℝ) (hx : ∀ i, logHeight₁ (x i) ≤ B) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ finrank ℚ K * (Real.log P.support.card +
      ∑ m ∈ P.support, Real.log (P.coeff m).natAbs) +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have key : ∀ m ∈ P.support, logHeight₁ (algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i) ≤
      finrank ℚ K * Real.log (P.coeff m).natAbs + (∑ i, (m i : ℝ)) * B := by
    intro m _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]; exact logHeightLeFinrank_6 _
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [Finset.sum_mul]
      gcongr with i
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have := logHeight₁_sum_le (K := K) P.support
    (fun m => algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i)
  rw [totalWeight_eq_finrank] at this
  linarith

private lemma logHeightLeFinrank_21 {β : K} {B : ℝ}
    (h : logHeight ![(1 : K), β] / finrank ℚ K ≤ B) : logHeight₁ β ≤ finrank ℚ K * B := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rwa [div_le_iff₀ hpos, mul_comm] at h

end HyperbolicUniformPointsCondition

section Primes

private lemma primeFactorsLeLog {N : ℕ} (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log q ≤ Real.log N := by
  calc ∑ q ∈ N.primeFactors, Real.log q = Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log N :=
        logBound_224 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd _))

private lemma sumBound_55 {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s ∪ t, f q ≤ ∑ q ∈ s, f q + ∑ q ∈ t, f q := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hf q)

private lemma biUnionLeSum {α : Type} (s : Finset α)
    (F : α → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s.biUnion F, f q ≤ ∑ a ∈ s, ∑ q ∈ F a, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sumBound_55 (s := F a) (t := s.biUnion F) hf]

variable {K : Type} [Field K] [NumberField K]

private def natDenominatorPrimeFactors (β : K) : Finset ℕ := (Algebra.natDenominator β).primeFactors

private lemma natDenominatorNeZero (β : K) : Algebra.natDenominator β ≠ 0 := by
  obtain ⟨n, hn, -, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hint
  intro h
  rw [h] at hint
  exact hn (Nat.eq_zero_of_zero_dvd hint)

private lemma logLeLogHeight_5 (β : K) :
    ∑ q ∈ natDenominatorPrimeFactors β, Real.log q ≤ logHeight₁ β := by
  have h0 := natDenominatorNeZero β
  refine (primeFactorsLeLog h0).trans ?_
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
    (natDenominator_le_mulHeight₁ β)

omit [NumberField K] in
private lemma asIdealNotMem_4 (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ} (hq : q.Prime)
    (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal) : (m : 𝓞 K) ∉ w.asIdeal := by
  intro hm
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (a : 𝓞 K) * q + b * m = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this
    exact this
  have : (1 : 𝓞 K) ∈ w.asIdeal := h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw)
    (w.asIdeal.mul_mem_left _ hm)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

private lemma valuationLeOne_34 (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ}
    {β : K} (hq : q.Prime) (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hint : IsIntegral ℤ ((m : K) * β)) : w.valuation K β ≤ 1 := by
  have h1 : w.valuation K ((m : K) * β) ≤ 1 := by
    have : (m : K) * β = algebraMap (𝓞 K) K (⟨(m : K) * β, hint⟩ : 𝓞 K) := rfl
    rw [this]
    exact w.valuation_le_one _
  have h2 : w.valuation K (m : K) = 1 := by
    have : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
    rw [this]
    exact w.valuation_eq_one_iff_notMem.2 (asIdealNotMem_4 w hq hqm hw)
  rwa [map_mul, h2, one_mul] at h1

private lemma valuationLeOne_35 (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} {β : K}
    (hq : q.Prime) (hw : (q : 𝓞 K) ∈ w.asIdeal) (hqS : q ∉ natDenominatorPrimeFactors β) :
    w.valuation K β ≤ 1 := by
  refine valuationLeOne_34 w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => hqS (Nat.mem_primeFactors.2 ⟨hq, h, natDenominatorNeZero β⟩)
  · rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul β

private lemma valuationLeOne_20 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L')) {q : ℕ} {β : L}
    (hq : q.Prime) (hw : (q : 𝓞 L') ∈ w.asIdeal) (hqS : q ∉ natDenominatorPrimeFactors β) :
    w.valuation L' (algebraMap L L' β) ≤ 1 := by
  refine valuationLeOne_34 w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => hqS (Nat.mem_primeFactors.2 ⟨hq, h, natDenominatorNeZero β⟩)
  · have hint := Algebra.isIntegral_natDenominator_smul β
    rw [nsmul_eq_mul] at hint
    have := hint.map (algebraMap L L').toIntAlgHom
    simpa using this

private lemma valuationEqOne_73 (w : HeightOneSpectrum (𝓞 K)) {β : K} (hβ : β ≠ 0)
    (h1 : w.valuation K β ≤ 1) (h2 : w.valuation K β⁻¹ ≤ 1) : w.valuation K β = 1 := by
  rw [map_inv₀] at h2
  have hpos : 0 < w.valuation K β := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hβ
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end Primes

section Bounds

private lemma logHeightLeFinrank_19 {L : Type} [Field L] [NumberField L] {θ : L} {d : ℕ}
    {B Bc : ℝ} (hd : finrank ℚ L ≤ d) (hθ : logHeight₁ θ ≤ B)
    (hc : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ Bc) (hB : 0 ≤ B) (hBc : 0 ≤ Bc) :
    logHeight₁ (Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ))) ≤
      finrank ℚ L * Real.log (d + 1) +
        (d + 1) * (2 * finrank ℚ L * (Bc + Real.log (d + 1)) + d * B) := by
  set p := Polynomial.derivative (minpoly ℚ θ) with hp
  have hN : p.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((minpoly.natDegree_le θ).trans hd))
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have differentiableOnEqExp : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  refine (logHeightLeFinrank_7 p θ).trans ?_
  have hN' : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hN
  have htermImpl : ∀ i ∈ Finset.range (p.natDegree + 1),
      2 * (finrank ℚ L : ℝ) * logHeight₁ (p.coeff i) + i * logHeight₁ θ ≤
        2 * finrank ℚ L * (Bc + Real.log (d + 1)) + d * B := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (Nat.lt_succ_iff.1 this).trans hN
    have hcoeff : logHeight₁ (p.coeff i) ≤ Bc + Real.log (d + 1) := by
      rw [hp, Polynomial.coeff_derivative]
      refine (logHeight₁_mul_le _ _).trans (add_le_add (hc _) ?_)
      have h1 := logHeightLeFinrank_29 (K := ℚ) (i + 1)
      rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
      push_cast at h1
      exact h1.trans (Real.log_le_log (by positivity) (by linarith))
    have hIcoMembership : (i : ℝ) * logHeight₁ θ ≤ d * B :=
      mul_le_mul hi' hθ (zero_le_logHeight₁ θ) hd0Impl
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ L)]
  have hsum := Finset.sum_le_sum htermImpl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hτ : 0 ≤ 2 * (finrank ℚ L : ℝ) * (Bc + Real.log (d + 1)) + d * B := by positivity
  have h1 : (finrank ℚ L : ℝ) * Real.log (p.natDegree + 1) ≤ finrank ℚ L * Real.log (d + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hw
  have h2 : ((p.natDegree + 1 : ℕ) : ℝ) * (2 * (finrank ℚ L : ℝ) * (Bc + Real.log (d + 1)) + d * B)
      ≤ (d + 1) * (2 * finrank ℚ L * (Bc + Real.log (d + 1)) + d * B) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
  linarith

private lemma addBound_241 {w d T P C' logLeNatAbs : ℝ} (hw : 0 ≤ w) (hWLeD : w ≤ d) (hT : 1 ≤ T)
    (hP : 0 ≤ P) (hC' : 0 ≤ C') (hlg : 0 ≤ logLeNatAbs) :
    w * logLeNatAbs + (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + logLeNatAbs) + d * (w * (P * T))) ≤
      w * ((logLeNatAbs + (d + 1) * (2 * (C' * (d * P + 1) + logLeNatAbs) + d * P)) * T) := by
  have hd : 0 ≤ d := hw.trans hWLeD
  have hPdimT : 0 ≤ P * T := mul_nonneg hP (by linarith)
  have e1 : w * logLeNatAbs ≤ w * (logLeNatAbs * T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlg hT) hw
  have e2 : C' * (w * (P * T) + 1) ≤ C' * ((d * P + 1) * T) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := mul_le_mul_of_nonneg_right hWLeD hPdimT
    linarith
  have e3Impl : 2 * w * (C' * (w * (P * T) + 1) + logLeNatAbs) ≤ 2 * w * (C' * ((d * P + 1) * T) + logLeNatAbs * T) :=
    mul_le_mul_of_nonneg_left (add_le_add e2 (le_mul_of_one_le_right hlg hT)) (by linarith)
  have e4 := mul_le_mul_of_nonneg_left (add_le_add_left e3Impl (d * (w * (P * T))))
    (by linarith : (0 : ℝ) ≤ d + 1)
  have e5 : w * (logLeNatAbs * T) + (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * ((d * P + 1) * T) +
      logLeNatAbs * T)) = w * ((logLeNatAbs + (d + 1) * (2 * (C' * (d * P + 1) + logLeNatAbs) + d * P)) * T) := by ring
  have e6 : (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + logLeNatAbs) + d * (w * (P * T))) =
      (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * (w * (P * T) + 1) + logLeNatAbs)) := by ring
  linarith

private lemma addLeMul_12 {w K1 K2 P T B : ℝ} (hw : 0 ≤ w) (hK1 : 0 ≤ K1) (hT : 1 ≤ T)
    (hB : K1 + K2 * P ≤ B) : w * K1 + K2 * (w * (P * T)) ≤ w * (B * T) := by
  have h1 : w * K1 ≤ w * K1 * T := le_mul_of_one_le_right (mul_nonneg hw hK1) hT
  have h2 : w * T * (K1 + K2 * P) ≤ w * T * B :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hw (by linarith))
  linarith

private lemma addBound_242 {ln P T A w w' d N : ℝ} (hln : ln ≤ P * T) (hMulNonneg_2 : 0 ≤ A * T)
    (hw' : w' ≤ d) (hw : w ≤ d) (hN : 0 ≤ N) :
    ln + N * (w' * (A * T)) + 2 * (w * (A * T)) ≤ (P + d * A * (N + 2)) * T := by
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' hMulNonneg_2) hN
  have t2 := mul_le_mul_of_nonneg_right hw hMulNonneg_2
  linarith

end Bounds

private def arithmeticAbelianHeights_270 (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

private def arithmeticAbelianHeights_181 (N : ℕ) : ℕ := arithmeticAbelianHeights_270 N * (1 + N + N * N)

private def arithmeticAbelianHeights_271 (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

private def arithmeticAbelianHeights_301 (c N : ℕ) : ℕ := N + arithmeticAbelianHeights_181 N + arithmeticAbelianHeights_271 c N

private def arithmeticAbelianHeights_254 (c N : ℕ) : ℕ := N + N * arithmeticAbelianHeights_301 c N * (3 * N + 6)

private lemma primrecGt_18 : Primrec fun x : ℕ × ℕ => arithmeticAbelianHeights_254 x.1 x.2 := by
  have add {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
    Primrec.nat_add.comp hf hg
  have mul {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x :=
    Primrec.nat_mul.comp hf hg
  have hN : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hk (k : ℕ) : Primrec fun _ : ℕ × ℕ => k := Primrec.const k
  have hS : Primrec fun x : ℕ × ℕ => arithmeticAbelianHeights_270 x.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (add hN (hk 1)) (mul (hk 2) hN)
  have hNN : Primrec fun x : ℕ × ℕ => x.2 * x.2 := mul hN hN
  have hN1 : Primrec fun x : ℕ × ℕ => x.2 + 1 := add hN (hk 1)
  have hD : Primrec fun x : ℕ × ℕ => arithmeticAbelianHeights_271 x.1 x.2 :=
    add hN1 (mul hN1 (add (mul (hk 2) (add (mul Primrec.fst (add hNN (hk 1))) hN1)) hNN))
  have hA : Primrec fun x : ℕ × ℕ => arithmeticAbelianHeights_301 x.1 x.2 :=
    add (add hN (mul hS (add (add (hk 1) hN) hNN))) hD
  exact add hN (mul (mul hN hA) (add (mul (hk 3) hN) (hk 6)))

private lemma computableGt_259 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun N => arithmeticAbelianHeights_254 (G N) N :=
  primrecGt_18.to_comp.comp (Computable.pair hG Computable.id)

private lemma supportLeTotalDegree_2 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (h : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ N := fun m hm i =>
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree P i).trans h)
  calc P.support.card ≤ (Finset.univ : Finset (σ → Fin (N + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun m i => (⟨min (m i) N, by omega⟩ : Fin (N + 1))) (fun _ _ => Finset.mem_univ _) ?_
        intro m hm m' hm' heq
        ext i
        have h1 := hle m (Finset.mem_coe.1 hm) i
        have h2 := hle m' (Finset.mem_coe.1 hm') i
        have h3 := congrArg Fin.val (congrFun heq i)
        simp only at h3
        omega
    _ = (N + 1) ^ Fintype.card σ := by simp

private lemma logBound_251 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (hσ : Fintype.card σ ≤ 2 * N) (hdegImpl : P.totalDegree ≤ N) (hcoImpl : ∀ a, |P.coeff a| ≤ N) :
    Real.log P.support.card + ∑ m ∈ P.support, Real.log (P.coeff m).natAbs +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * N ≤ (arithmeticAbelianHeights_181 N : ℝ) := by
  have hS : (P.support.card : ℝ) ≤ arithmeticAbelianHeights_270 N := by
    exact_mod_cast (supportLeTotalDegree_2 P hdegImpl).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) hσ)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.log P.support.card ≤ P.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have h2 : ∑ m ∈ P.support, Real.log (P.coeff m).natAbs ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m _ => ?_).trans (nsmul_eq_mul _ _).le
    have hc : ((P.coeff m).natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact hcoImpl m
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hc)
  have h3 : ∑ m ∈ P.support, ∑ i, (m i : ℝ) ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m hm => ?_).trans (nsmul_eq_mul _ _).le
    have hd := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)] at hd
    exact_mod_cast hd.trans hdegImpl
  have h3Impl := mul_le_mul_of_nonneg_right h3 hN
  have h4 : (P.support.card : ℝ) * N ≤ arithmeticAbelianHeights_270 N * N := mul_le_mul_of_nonneg_right hS hN
  have h5 : (P.support.card : ℝ) * N * N ≤ arithmeticAbelianHeights_270 N * N * N :=
    mul_le_mul_of_nonneg_right h4 hN
  have hF : (arithmeticAbelianHeights_181 N : ℝ) = arithmeticAbelianHeights_270 N * (1 + N + N * N) := by
    simp only [arithmeticAbelianHeights_181]; push_cast; ring
  rw [hF]
  nlinarith

theorem computableGtIntermediateField : ComputableConditionCondition_12 := by
  rintro ⟨G, hCoeffMemSubring, hCLeH_2⟩
  refine ⟨fun N => arithmeticAbelianHeights_254 (G N) N, computableGt_259 hCoeffMemSubring, ?_⟩
  intro 𝒞 N g d intermediateFieldInProof_6 C₀ a₀ α hsize hCoeffLeN hDLeN hKN hgood_5
  obtain ⟨-, -, -, -, -, -, hNBound_7, hNBound_9, hNatDegreeEqLtSuccSelf, -, -, -, hWDvdN, -, -⟩ := hsize
  have carrierInProof_16 := hCLeH_2 N d hDLeN
  set P : ℝ := (N : ℝ) with hPdef
  set C' : ℝ := (G N : ℝ) with natDenominatorInProof_4
  have hP : 0 ≤ P := Nat.cast_nonneg N
  have hLeMaxLeftIdentity_7 : (C₀ : ℝ) ≤ P := by rw [hPdef]; exact_mod_cast hgood_5
  have hC' : 0 ≤ C' := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hNatDenominator : (d : ℝ) ≤ N := by exact_mod_cast hDLeN
  have hlg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [hd0Impl])
  have hK1 : ∀ f, 0 ≤ Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs := fun f =>
    add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  set natDenominatorInProof_2 : ℝ := (arithmeticAbelianHeights_181 N : ℝ) with natDenominatorInProof_3
  have hLogSupport : ∀ f, (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P ≤ natDenominatorInProof_2 := fun f =>
    logBound_251 (𝒞.W f) (by rw [Fintype.card_sum]; omega) (hWDvdN f).1 (hWDvdN f).2
  set castInProof_2 : ℝ := Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P) with logInProof_184
  have hCastEqBy : castInProof_2 ≤ arithmeticAbelianHeights_271 (G N) N := by
    have hl : Real.log ((d : ℝ) + 1) ≤ N + 1 :=
      (Real.log_le_self (by linarith only [hd0Impl])).trans (by linarith only [hNatDenominator])
    simp only [logInProof_184, hPdef, natDenominatorInProof_4, arithmeticAbelianHeights_271]
    push_cast
    gcongr
  set A : ℝ := (arithmeticAbelianHeights_301 (G N) N : ℝ) with hAEqAdd
  have hAEqAdd_3 : A = P + natDenominatorInProof_2 + (arithmeticAbelianHeights_271 (G N) N : ℝ) := by
    simp only [hAEqAdd, arithmeticAbelianHeights_301, hPdef, natDenominatorInProof_3]; push_cast; ring
  have hProjectiveVarietiesBound : 0 ≤ natDenominatorInProof_2 := Nat.cast_nonneg _
  have hMulEqMulNonneg_8 : (0 : ℝ) ≤ arithmeticAbelianHeights_271 (G N) N := Nat.cast_nonneg _
  have absoluteValueInProof_13 : P ≤ A := by rw [hAEqAdd_3]; linarith only [hProjectiveVarietiesBound, hMulEqMulNonneg_8]
  have hNatDenominator_2 : natDenominatorInProof_2 ≤ A := by rw [hAEqAdd_3]; linarith only [hP, hMulEqMulNonneg_8]
  have hCastIdentity : castInProof_2 ≤ A := by rw [hAEqAdd_3]; linarith only [hP, hProjectiveVarietiesBound, hCastEqBy]
  have hA : 0 ≤ A := hP.trans absoluteValueInProof_13
  have hcard : (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) : ℝ) + 2 ≤ 3 * N + 6 := by
    have : Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2 ≤ 3 * N + 6 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact_mod_cast this
  have hconst : P + d * A * (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2) ≤
      (arithmeticAbelianHeights_254 (G N) N : ℝ) := by
    have e : (arithmeticAbelianHeights_254 (G N) N : ℝ) = P + N * A * (3 * N + 6) := by
      simp only [arithmeticAbelianHeights_254, hPdef, hAEqAdd]; push_cast; ring
    rw [e]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right hNatDenominator hA) hcard (by positivity)
      (by positivity)]
  intro L L' _ _ _ _ _ t y D n hgood hvalid hbdd hPolynomialIdentity_8 intermediateFieldAdjoin_53 hx hG hn hLogLeAdd_2
  beta_reduce
  classical
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  generalize hTdef : logHeightFinrank t + 1 = T at *
  have hT : 1 ≤ T := by linarith only [hJImpl, hTdef]
  have hT0Impl : 0 ≤ T := by linarith only [hT]
  have hMulNonneg_2 : 0 ≤ A * T := mul_nonneg hA hT0Impl
  have hPdimT : 0 ≤ P * T := mul_nonneg hP hT0Impl
  have hFinrankEqHgood_2 : finrank ℚ L' ≤ d := hgood.1
  have hValuePos_33 : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have hWLeD : finrank ℚ L ≤ d := hValuePos_33.trans hFinrankEqHgood_2
  have hFinrankIdentity_25 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hFinrankEqHgood_2
  have hwr : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hWLeD
  have hw' : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have scaleInProof_5 : C₀ * T ≤ P * T := mul_le_mul_of_nonneg_right hLeMaxLeftIdentity_7 hT0Impl
  have hFinrankIdentity_28 : (finrank ℚ L' : ℝ) * (P * T) ≤ finrank ℚ L' * (A * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right absoluteValueInProof_13 hT0Impl) hw'
  have hxH : ∀ v, logHeight₁ (D.valuationIdentity_4 t y v) ≤ finrank ℚ L' * (P * T) := fun v =>
    logHeightLeFinrank_21 ((hx v).trans scaleInProof_5)
  have hGH : logHeight₁ D.G ≤ finrank ℚ L' * (P * T) := logHeightLeFinrank_21 (hG.trans scaleInProof_5)
  have hLogHeightIdentity_12 : logHeight₁ D.polynomialMvPolynomial ≤ finrank ℚ L * (P * T) :=
    logHeightLeFinrank_21 (intermediateFieldAdjoin_53.trans scaleInProof_5)
  have argumentInProof_12 : ∀ f, logHeight₁ (MvPolynomial.aeval (D.valuationIdentity_4 t y) (𝒞.W f)) ≤
      finrank ℚ L' * (A * T) := fun f =>
    (logHeightLeFinrank_18 (𝒞.W f) (D.valuationIdentity_4 t y) _ hxH).trans
      (addLeMul_12 hw' (hK1 f) hT ((hLogSupport f).trans hNatDenominator_2))
  have hcoefImpl : ∀ k, logHeight₁ ((minpoly ℚ D.polynomialMvPolynomial).coeff k) ≤
      C' * (finrank ℚ L * (P * T) + 1) := by
    intro k
    have h := (carrierInProof_16 L hWLeD D.polynomialMvPolynomial hvalid.2.1).1 k
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight_swap,
      ← logHeight₁_eq_logHeight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hLogHeightIdentity_12]) hC')
  have hLogHeightBound : logHeight₁ (Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial))) ≤
      finrank ℚ L * (A * T) := by
    have h := (logHeightLeFinrank_19 hWLeD hLogHeightIdentity_12 hcoefImpl (mul_nonneg hw hPdimT)
      (mul_nonneg hC' (add_nonneg (mul_nonneg hw hPdimT) zero_le_one))).trans
      (addBound_241 hw hwr hT hP hC' hlg)
    rw [← logInProof_184] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastIdentity hT0Impl) hw)
  have hValueNonneg_36 : Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ D.polynomialMvPolynomial).aeval_derivative_ne_zero (minpoly.aeval ℚ D.polynomialMvPolynomial)
  have hG0Impl : D.G ≠ 0 := hvalid.2.2.2.1
  have hx0 : D.valuationIdentity_4 t y (Sum.inl a₀) ≠ 0 := by
    have h : D.valuationIdentity_4 t y (Sum.inl a₀) = algebraMap L L' (D.s * t a₀) := rfl
    rw [h]
    exact (map_ne_zero _).2 (mul_ne_zero hvalid.2.2.1 hgood.2.2.2.2.1)
  obtain ⟨f₀, hPolynomialGtAlgebraMap⟩ : ∃ f₀, MvPolynomial.aeval (D.valuationIdentity_4 t y) (𝒞.W f₀) ≠ 0 := by
    let φ : L' →+* ℂ := (IsAlgClosed.lift : L' →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨⟨f₀, hf₀⟩, -⟩ := hbdd.2.2.2.2.2.1 φ
    refine ⟨f₀, fun h => ?_⟩
    have h1 : D.omega t y f₀ = MvPolynomial.aeval (D.valuationIdentity_4 t y) (𝒞.W f₀) / D.G := rfl
    rw [h, zero_div] at h1
    rw [h1, map_zero, norm_zero] at hf₀
    exact absurd hf₀ (not_le.2 (Real.exp_pos _))
  let e : Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ) → L' :=
    Sum.elim ![D.G, D.G⁻¹, (D.valuationIdentity_4 t y (Sum.inl a₀))⁻¹,
      (MvPolynomial.aeval (D.valuationIdentity_4 t y) (𝒞.W f₀))⁻¹]
      (Sum.elim (D.valuationIdentity_4 t y) fun f => MvPolynomial.aeval (D.valuationIdentity_4 t y) (𝒞.W f))
  let e₂ : Fin 2 → L := ![Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial)),
    (Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial)))⁻¹]
  have heH : ∀ i, logHeight₁ (e i) ≤ finrank ℚ L' * (A * T) := by
    rintro (i | (v | f))
    · fin_cases i
      · exact hGH.trans hFinrankIdentity_28
      · exact (logHeight₁_inv D.G).le.trans (hGH.trans hFinrankIdentity_28)
      · exact (logHeight₁_inv _).le.trans ((hxH _).trans hFinrankIdentity_28)
      · exact (logHeight₁_inv _).le.trans (argumentInProof_12 f₀)
    · exact (hxH v).trans hFinrankIdentity_28
    · exact argumentInProof_12 f
  have hLogHeightEqBy_9 : ∀ i, logHeight₁ (e₂ i) ≤ finrank ℚ L * (A * T) := by
    intro i
    fin_cases i
    · exact hLogHeightBound
    · exact (logHeight₁_inv _).le.trans hLogHeightBound
  refine ⟨(n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => natDenominatorPrimeFactors (e i)) ∪
    Finset.univ.biUnion fun i => natDenominatorPrimeFactors (e₂ i), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    rcases hq with (h | ⟨i, h⟩) | ⟨i, h⟩ <;> exact Nat.prime_of_mem_primeFactors h
  · unfold PadicValNatData.PrimeIsDedekindDomainCondition PadicValNatData.IsDedekindDomainHeightOneSpectrum PadicValNatData.IsDedekindDomainHeightOneSpectrum_2
    refine ⟨fun q hq hqnImpl => ?_, fun q hq hqS => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 hqnImpl, Int.natAbs_ne_zero.2 hn.ne'⟩))
    have hE : ∀ i, q ∉ natDenominatorPrimeFactors (e i) := fun i h => hqS (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
    have monicInProof_35 : ∀ i, q ∉ natDenominatorPrimeFactors (e₂ i) := fun i h => hqS (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have hvImpl : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (e i) ≤ 1 := fun w hw i => valuationLeOne_35 w hq hw (hE i)
    have hv₂ : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (algebraMap L L' (e₂ i)) ≤ 1 := fun w hw i =>
      valuationLeOne_20 w hq hw (monicInProof_35 i)
    refine ⟨fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨fun a => hvImpl w hw (Sum.inr (Sum.inl (Sum.inl a))),
      a₀, ?_⟩, fun j w hw => hvImpl w hw (Sum.inr (Sum.inl (Sum.inr j))),
      fun w hw => ⟨fun f => hvImpl w hw (Sum.inr (Sum.inr f)), f₀, ?_⟩⟩
    · refine valuationEqOne_73 w ((map_ne_zero _).2 hValueNonneg_36) (hv₂ w hw 0) ?_
      rw [← map_inv₀]
      exact hv₂ w hw 1
    · exact valuationEqOne_73 w hG0Impl (hvImpl w hw (Sum.inl 0)) (hvImpl w hw (Sum.inl 1))
    · exact valuationEqOne_73 w hx0 (hvImpl w hw (Sum.inr (Sum.inl (Sum.inl a₀))))
        (hvImpl w hw (Sum.inl 2))
    · exact valuationEqOne_73 w hPolynomialGtAlgebraMap (hvImpl w hw (Sum.inr (Sum.inr f₀))) (hvImpl w hw (Sum.inl 3))
  · have logInProof_150 : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
    have s1 := sumBound_55
      (s := n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => natDenominatorPrimeFactors (e i))
      (t := Finset.univ.biUnion fun i => natDenominatorPrimeFactors (e₂ i)) logInProof_150
    have s2 := sumBound_55 (s := n.natAbs.primeFactors)
      (t := Finset.univ.biUnion fun i => natDenominatorPrimeFactors (e i)) logInProof_150
    have s3Impl := biUnionLeSum Finset.univ (fun i => natDenominatorPrimeFactors (e i)) logInProof_150
    have s4Impl := biUnionLeSum Finset.univ (fun i => natDenominatorPrimeFactors (e₂ i)) logInProof_150
    have cardGt : ∑ q ∈ n.natAbs.primeFactors, Real.log q ≤ Real.log n := by
      have := primeFactorsLeLog (Int.natAbs_ne_zero.2 hn.ne')
      rwa [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)] at this
    have synthInstanceCheckSynthOrder : ∑ i, ∑ q ∈ natDenominatorPrimeFactors (e i), Real.log q ≤
        Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) * (finrank ℚ L' * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (logLeLogHeight_5 (e i)).trans (heH i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have valuationSubringMembership : ∑ i, ∑ q ∈ natDenominatorPrimeFactors (e₂ i), Real.log q ≤ 2 * (finrank ℚ L * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (logLeLogHeight_5 (e₂ i)).trans (hLogHeightEqBy_9 i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hLamIdentity_5 := addBound_242 (hLogLeAdd_2.trans scaleInProof_5) hMulNonneg_2 hFinrankIdentity_25 hwr
      (Nat.cast_nonneg (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ))))
    have hMulLeMulOfNonnegRightIdentity := mul_le_mul_of_nonneg_right hconst hT0Impl
    linarith only [s1, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder, valuationSubringMembership, hLamIdentity_5, hMulLeMulOfNonnegRightIdentity]

end Arithmetic.AbelianHeights
