import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

section CharZeroIntermediateFieldCondition_9

variable {K : Type} [Field K]

private lemma maxLeB {v : AbsoluteValue K ℝ} {w : K} {N : ℕ} {B : ℝ} (hN : N ≠ 0)
    (hB : 1 ≤ B)
    (h : 1 < v w → v w ^ N ≤ B * v w ^ (N - 1)) : max (v w) 1 ≤ B := by
  refine max_le ?_ hB
  rcases le_or_gt (v w) 1 with hw | hw
  · exact hw.trans hB
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hpos : 0 < v w ^ n := pow_pos (zero_lt_one.trans hw) _
  have := h hw
  simp only [Nat.succ_sub_one, pow_succ] at this
  rw [mul_comm B] at this
  exact le_of_mul_le_mul_left this hpos

private lemma equivLeUniv (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {w : K} (hw : 1 ≤ v w) {k : ℕ}
    (hk : k ∈ Finset.range N) :
    v (c k * w ^ k) ≤ (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) := by
  rw [map_mul, map_pow]
  have hk' : k ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  gcongr
  exact Finset.le_prod_max_one hk fun j => v (c j)

private lemma nNeZero {N : ℕ} {c : ℕ → K} {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    N ≠ 0 := by
  rintro rfl
  simp at h

private lemma powEqRange_6 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    v w ^ N = v (∑ k ∈ Finset.range N, c k * w ^ k) := by
  rw [← map_pow, eq_neg_of_add_eq_zero_left h, AbsoluteValue.map_neg]

private lemma maxLeRange_6 (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    max (v w) 1 ≤ N * ∏ k ∈ Finset.range N, max (v (c k)) 1 := by
  have hN := nNeZero h
  have hP : 1 ≤ ∏ k ∈ Finset.range N, max (v (c k)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right ..
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  refine maxLeB hN (one_le_mul_of_one_le_of_one_le hN1 hP) fun hw => ?_
  rw [powEqRange_6 v h]
  refine (v.sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range N, v (c k * w ^ k)
      ≤ ∑ _k ∈ Finset.range N, (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) :=
        Finset.sum_le_sum fun k hk => equivLeUniv v c hw.le hk
    _ = N * (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private lemma maxLeRange_8 {v : AbsoluteValue K ℝ}
    (hvImpl : IsNonarchimedean v) {N : ℕ}
    (c : ℕ → K) {w : K} (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    max (v w) 1 ≤ ∏ k ∈ Finset.range N, max (v (c k)) 1 := by
  have hN := nNeZero h
  have hs : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN
  refine maxLeB hN (Finset.one_le_prod₀ fun _ _ => le_max_right ..) fun hw => ?_
  rw [powEqRange_6 v h]
  exact (hvImpl.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ fun k hk => equivLeUniv v c hw.le hk)

open Height AdmissibleAbsValues in
private lemma mulHeightLeTotalWeight_2 [AdmissibleAbsValues K] {N : ℕ} (c : ℕ → K) {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    mulHeight₁ w ≤ (N : ℝ) ^ totalWeight K * ∏ k ∈ Finset.range N, mulHeight₁ (c k) := by
  simp only [mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
        ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ => by positivity
  · exact Multiset.prod_map_nonneg fun _ _ => by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ =>
        maxLeRange_6 v c h
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ => by positivity) (by fun_prop) fun v =>
      maxLeRange_8 (isNonarchimedean _ v.prop) c h

private lemma abcStatementLeLog_5 [NumberField K] {N : ℕ} (c : ℕ → K) {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    AbcStatement.ht w ≤ Real.log N + ∑ k ∈ Finset.range N, AbcStatement.ht (c k) := by
  have hN := nNeZero h
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have differentiableOnEqExp : Height.logHeight₁ w ≤ Module.finrank ℚ K * Real.log N +
      ∑ k ∈ Finset.range N, Height.logHeight₁ (c k) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [Height.logHeight₁_eq_log_mulHeight₁, ← NumberField.totalWeight_eq_finrank K]
    refine (Real.log_le_log (Height.mulHeight₁_pos w) (mulHeightLeTotalWeight_2 c h)).trans_eq ?_
    rw [Real.log_mul (pow_ne_zero _ hNpos.ne')
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Height.mulHeight₁_ne_zero _),
      Real.log_pow, Real.log_prod (fun _ _ => Height.mulHeight₁_ne_zero _)]
    rfl
  unfold AbcStatement.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end CharZeroIntermediateFieldCondition_9

private lemma mvPolynomialEqCoeff_10 {P : subringInProof_4 F} {d : ℕ} (hP : P.IsHomogeneous d) (z : F) :
    MvPolynomial.eval ![0, z] P = P.coeff (Finsupp.single 1 d) * z ^ d := by
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNeInProof
    have hdegImpl : m 0 + m 1 = d := by
      simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two] using hP (MvPolynomial.mem_support_iff.mp hm)
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hNeInProof
      ext i
      fin_cases i
      · simpa using h0
      · simp only [h0, zero_add] at hdegImpl
        simpa using hdegImpl
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

theorem abcStatementLeSupportCoeff [NumberField F] {N : ℕ} {G : (subringInProof_4 F)[X]} (hF : SubfieldWittVectorCondition 1 N G) {y z : F}
    (hz : z ≠ 0)
    (h : valueImpl G 0 y z = 0) : AbcStatement.ht (y / z) ≤ supportCoeff_3 G + (N + 1) ^ 2 := by
  set c : ℕ → F := fun k => (G.coeff k).coeff (Finsupp.single 1 (N - k)) with hc
  have logHeightLeFinrank : ∀ k ≤ N, MvPolynomial.eval ![0, z] (G.coeff k) = c k * z ^ (N - k) := fun k hk => by
    have := mvPolynomialEqCoeff_10 (hF.hom k hk) z
    rw [one_mul] at this
    exact this
  have encodeInProof_9 : G.coeff N = 1 := hF.deg ▸ hF.monic.coeff_natDegree
  have cardInProof_126 : c N = 1 := by simp [hc, encodeInProof_9]
  have hsum : ∑ k ∈ Finset.range (N + 1), c k * z ^ (N - k) * y ^ k = 0 := by
    rw [valueImpl, eval₂_eq_sum_range, hF.deg] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k hk => by
      rw [logHeightLeFinrank k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have integerInProof_16 : z ^ N ≠ 0 := pow_ne_zero _ hz
  have key : z ^ N * ((y / z) ^ N + ∑ k ∈ Finset.range N, c k * (y / z) ^ k) =
      ∑ k ∈ Finset.range (N + 1), c k * z ^ (N - k) * y ^ k := by
    rw [Finset.sum_range_succ, cardInProof_126, Nat.sub_self, pow_zero, one_mul, one_mul, mul_add,
        Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := (Finset.mem_range.mp hk).le
      have hzkImpl : z ^ k ≠ 0 := pow_ne_zero _ hz
      rw [div_pow, ← pow_sub_mul_pow z hkN]
      field_simp
    · rw [div_pow]
      field_simp
  have oneLeExpExp : (y / z) ^ N + ∑ k ∈ Finset.range N, c k * (y / z) ^ k = 0 :=
    (mul_eq_zero.mp (key.trans hsum)).resolve_left integerInProof_16
  have hnn : ∀ x : F, 0 ≤ AbcStatement.ht x := fun x =>
      div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hP0 : ∀ P : subringInProof_4 F, 0 ≤ hP P := fun P => Finset.sum_nonneg fun _ _ => hnn _
  have hTotalDegreeLePow : ∀ k, AbcStatement.ht (c k) ≤ hP (G.coeff k) := fun k => by
    by_cases hm : Finsupp.single 1 (N - k) ∈ (G.coeff k).support
    · unfold D.hP
      exact Finset.single_le_sum (f := fun m => AbcStatement.ht ((G.coeff k).coeff m))
          (fun m _ => hnn _) hm
    · rw [show c k = 0 from MvPolynomial.notMem_support_iff.mp hm]
      simpa [AbcStatement.ht] using hP0 (G.coeff k)
  have hExteriorPowerMembership : ∑ k ∈ Finset.range N, AbcStatement.ht (c k) ≤ supportCoeff_3 G := by
    classical
    refine (Finset.sum_le_sum fun k _ => hTotalDegreeLePow k).trans ?_
    rw [← Finset.sum_subset (Finset.filter_subset (fun k => G.coeff k ≠ 0) (Finset.range N))
      (fun k hk hk' => by
        have : G.coeff k = 0 := by
          simp only [Finset.mem_filter, not_and, not_not] at hk'
          exact hk' hk
        simp [this, D.hP])]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Polynomial.mem_support_iff.mpr (Finset.mem_filter.mp hk).2) fun k _ _ => hP0 _
  have differentiableOnEqExp : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg N)
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := abcStatementLeLog_5 c oneLeExpExp
  nlinarith

end ExplicitBounds.CurveHeights.SmoothEtaleChart
