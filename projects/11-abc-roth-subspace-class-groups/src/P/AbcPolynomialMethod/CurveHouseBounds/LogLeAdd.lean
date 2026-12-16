import P.AbcPolynomialMethod.CurveHouseBounds.Subring
import P.AbcPolynomialMethod.CurveHouseBounds.SupportHouse
import P.AbcPolynomialMethod.PowerBasisCoordinates.ProdEqNorm
import P.AbcPolynomialMethod.NumberFieldAbcTriples.AbcStatementBound
import P.AbcPolynomialMethod.NumberFieldAbcTriples.FinrankEqNormFinrank
import P.AbcPolynomialMethod.NumberFieldAbcTriples.PowLeMul

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Module ArithmeticProofFramework Arithmetic.D

section
variable {F : Type} [Field F] [NumberField F]

theorem logPos_12 (x : F) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 F, (y : F) = n * x) ∧ Real.log n ≤ finrank ℚ F * AbcStatement.ht x ∧
      Real.log (max 1 (house x)) ≤ finrank ℚ F * AbcStatement.ht x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb0Impl
  change ∃ n : ℕ, _ ∧ (∃ y : 𝓞 F, (y : F) = n * ((a : F) / b)) ∧ _ ∧ _
  have hF := AbsNormFinrankPosTheory.finrankEqNormFinrank F a b hb0Impl
  set I : Ideal (𝓞 F) := Ideal.span {a, b}
  have hbIImpl : b ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hbIImpl)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hb0Impl hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    intro h
    rw [h, Ideal.mem_bot] at hbIImpl
    exact hb0Impl hbIImpl
  have differentiableOnEqExp : AbsNormFinrankPosTheory.normFinrank b =
      Real.log (Ideal.absNorm I : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [AbsNormFinrankPosTheory.normFinrank, ← Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0),
      ← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  set t := (a : F) / b
  have htermImpl : ∀ w : InfinitePlace F, 0 ≤ (w.mult : ℝ) * Real.log (max 1 (w t)) :=
    fun w ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) :=
    Finset.sum_nonneg fun w _ ↦ htermImpl w
  have hbound (w : InfinitePlace F) : Real.log (max 1 (w t)) ≤ finrank ℚ F * AbcStatement.ht t := by
    have h1 := Finset.single_le_sum (fun v _ ↦ htermImpl v) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w t)) ≤ (w.mult : ℝ) * Real.log (max 1 (w t)) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) (by exact_mod_cast w.mult_pos)
    have := Real.log_natCast_nonneg (Ideal.absNorm B)
    linarith
  have hd : 0 ≤ finrank ℚ F * AbcStatement.ht t := mul_nonneg (Nat.cast_nonneg _) (valueNonneg_2 t)
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 F) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) (Ideal.subset_span (by simp))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 F) F) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : F) * (b : F) = (Ideal.absNorm B : F) * (a : F) at e
    change (y : F) = _ * ((a : F) / b)
    rw [mul_div_assoc', eq_div_iff hbF, e]
  · refine logLeB_2 hd
      (NormEmbeddingLeHousePowerBasisTheory.houseLeB_5 _ (Real.exp_pos _).le fun φ ↦ ?_)
    have hw := hbound (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at hw
    exact xLeExp_3 hw

theorem logPos_15 {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ∈ s, ∃ y : 𝓞 F, (y : F) = n * x i) ∧
      Real.log n ≤ ∑ i ∈ s, finrank ℚ F * AbcStatement.ht (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, hy, hl⟩ := ih
    obtain ⟨k, hk, ⟨z, hz⟩, hlk, -⟩ := logPos_12 (x i)
    refine ⟨k * n, Nat.mul_pos hk hn, fun l hl' ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl' with rfl | hl'
      · exact ⟨z * n, by push_cast; linear_combination (n : F) * hz⟩
      · obtain ⟨y, hy'⟩ := hy l hl'
        exact ⟨k * y, by push_cast; linear_combination (k : F) * hy'⟩
    · rw [Finset.sum_insert hi, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith

theorem abcStatementBound (y : F) (n : ℕ) :
    AbcStatement.ht (y + n) ≤ AbcStatement.ht y + n * Real.log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (AbsNormFinrankPosTheory.abcStatementIdentity_5 F (y + n)).1
    push_cast
    rw [← add_assoc]
    linarith

theorem abcStatementBound_4 (y : F) (n : ℕ) :
    AbcStatement.ht (y - n) ≤ AbcStatement.ht y + n * Real.log 2 := by
  have h1 := (AbsNormFinrankPosTheory.abcStatementIdentity_5 F (y - n)).2.2.2.2
  have h2 := abcStatementBound (-y) n
  have h3 := (AbsNormFinrankPosTheory.abcStatementIdentity_5 F y).2.2.2.2
  rw [show -(y - n) = -y + n by ring] at h1
  linarith

theorem abcStatementLeArithmetic {c y : 𝓞 F} (hc : c ≠ 0) {t : F} (hy : (y : F) = c * t)
    (ht2Impl : ∀ w : InfinitePlace F, w t ≤ 2) : AbcStatement.ht t ≤ Arithmetic.modularFormCard.varLocalHeight c + Real.log 2 := by
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have hF := AbsNormFinrankPosTheory.finrankEqNormFinrank F y c hc
  rw [show (y : F) / c = t by rw [hy]; field_simp] at hF
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) ≤
      finrank ℚ F * Real.log 2 := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (max_le one_le_two (ht2Impl w))) (Nat.cast_nonneg _)
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hI := Real.log_natCast_nonneg (Ideal.absNorm (Ideal.span {y, c}))
  have hN := (AbsNormFinrankPosTheory.normFinrankNonneg c hc).2
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ hd
  rw [mul_add]
  linarith

omit [NumberField F] in
private theorem mvPolynomialEqSupport_7 (p : subringInProof_4 F) (m j : F) (c : ℕ) :
    MvPolynomial.C (m ^ c) * subringInProof_72 m j p = ∑ e ∈ p.support,
      MvPolynomial.C (p.coeff e * m ^ (e 0 + e 1 + c)) *
        ((MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) ^ e 0 *
          MvPolynomial.X 1 ^ e 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, subringEqMvPolynomial_3, subringEqMvPolynomial_4, subringEqMvPolynomial_2, mul_pow, pow_add]
  ring

omit [NumberField F] in
theorem mvPolynomialMembership_16 (p : subringInProof_4 F) (m j c : ℕ)
    (hint : ∀ e ∈ p.support, ∃ y : 𝓞 F, (y : F) = p.coeff e * (m : F) ^ (e 0 + e 1 + c)) :
    MvPolynomial.C ((m : F) ^ c) * subringInProof_72 (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [mvPolynomialEqSupport_7]
  refine Subring.sum_mem _ fun e he ↦ Subring.mul_mem _ ?_
    (Subring.mul_mem _ (Subring.pow_mem _ ?_ _) (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := hint e he
    exact ⟨MvPolynomial.C y, by rw [MvPolynomial.map_C, ← hy]⟩
  · exact ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, by simp⟩
  · exact ⟨MvPolynomial.X 1, by simp⟩

private theorem supportHouseLeSupport_4 (p : subringInProof_4 F) (m j c : ℕ) :
    supportHouse (MvPolynomial.C ((m : F) ^ c) * subringInProof_72 (m : F) (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [mvPolynomialEqSupport_7]
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  refine (supportHouseBound _ _).trans ?_
  rw [MvPolynomial.C_apply, supportHouseEqHouse_5]
  refine mul_le_mul_of_nonneg_left ((supportHouseBound _ _).trans ?_) (house_nonneg _)
  have h1 := (supportHouseLeMax _ (e 0)).trans (pow_le_pow_left₀ (supportHouseNonneg _)
    (supportHouseLeAdd_6 (F := F) j) _)
  have h2 : supportHouse ((MvPolynomial.X 1 : subringInProof_4 F) ^ e 1) ≤ 1 :=
    (supportHouseLeMax _ _).trans (by rw [supportHouseEqOne_4, one_pow])
  simpa using mul_le_mul h1 h2 (supportHouseNonneg _) (by positivity)

theorem logLeAdd_4 {p : subringInProof_4 F} {n : ℕ} (hp : p.IsHomogeneous n)
    (m j c : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    (hpL : ∀ e, Real.log (max 1 (house (p.coeff e))) ≤ L)
    (hLogLeL : Real.log m ≤ L) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1
        (house ((MvPolynomial.C ((m : F) ^ c) * subringInProof_72 (m : F) (j : F) p).coeff e'))) ≤
      n + (1 + n + c) * L + n * j := by
  have hExpEqLogLeIffLeExp_3 : (m : ℝ) ≤ Real.exp L := (Real.log_le_iff_le_exp (by exact_mod_cast hm)).1 hLogLeL
  set B := (1 + n + c) * L + n * j
  have htermImpl : ∀ e ∈ p.support,
      house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤ Real.exp B := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    simp only [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Pi.one_apply,
      smul_eq_mul, mul_one, implies_true] at hw
    rw [hw]
    have h2 : house ((m : F) ^ (n + c)) ≤ Real.exp L ^ (n + c) := by
      rw [← Nat.cast_pow, houseEqN, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hExpEqLogLeIffLeExp_3 _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ n :=
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (j : ℝ)]) _).trans
        (pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) (by omega))
    calc house (p.coeff e * (m : F) ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ (Real.exp L * Real.exp L ^ (n + c)) * Real.exp j ^ n :=
          mul_le_mul ((house_mul_le _ _).trans (mul_le_mul (xLeExp_3 (hpL e)) h2
            (house_nonneg _) (Real.exp_pos _).le)) h3 (by positivity) (by positivity)
      _ = Real.exp B := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hcard : (p.support.card : ℝ) ≤ Real.exp n :=
    (Nat.cast_le.2 (supportLeAdd hp)).trans (by
      push_cast
      linarith [Real.add_one_le_exp (n : ℝ)])
  refine logLeB_2 (by positivity) ((houseLeSupportHouse _ _).trans
    ((supportHouseLeSupport_4 p m j c).trans ?_))
  calc ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ p.support.card * Real.exp B := by
        simpa using Finset.sum_le_sum htermImpl
    _ ≤ Real.exp n * Real.exp B := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (n + (1 + n + c) * L + n * j) := by rw [← Real.exp_add, add_assoc]

end

end ExplicitBounds.CurvesImpl
